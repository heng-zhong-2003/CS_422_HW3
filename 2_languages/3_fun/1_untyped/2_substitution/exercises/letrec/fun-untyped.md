// Extracted K blocks; see SOURCE.md and the upstream license.
requires "substitution.md"
//requires "modules/pattern-matching.k"

module FUN-UNTYPED-COMMON
  imports DOMAINS-SYNTAX

  syntax Name
  syntax Names ::= List{Name,","} [overload(exps)]

  syntax Exp ::= Int | Bool | String | Name
               | "(" Exp ")"                       [bracket]
  syntax Exps  ::= List{Exp,","} [strict, overload(exps)]
  syntax Val ::= Int | Bool | String | Name
  syntax Exp ::= Val
  syntax Exps ::= Vals
  syntax Vals ::= Names
  syntax Vals ::= List{Val,","} [overload(exps)]

  syntax Exp ::= left:
                 Exp "*" Exp                       [strict, group(arith)]
               | Exp "/" Exp                       [strict, group(arith)]
               | Exp "%" Exp                       [strict, group(arith)]
               > left:
                 Exp "+" Exp                       [strict, left, group(arith)]
               | Exp "^" Exp                       [strict, left, group(arith)]
               | Exp "-" Exp                       [strict, prefer, group(arith)]
               | "-" Exp                           [strict, group(arith)]
               > non-assoc:
                 Exp "<" Exp                       [strict, group(arith)]
               | Exp "<=" Exp                      [strict, group(arith)]
               | Exp ">" Exp                       [strict, group(arith)]
               | Exp ">=" Exp                      [strict, group(arith)]
               | Exp "==" Exp                      [strict, group(arith)]
               | Exp "!=" Exp                      [strict, group(arith)]
               > "!" Exp                           [strict, group(arith)]
               > Exp "&&" Exp                      [strict(1), left, group(arith)]
               > Exp "||" Exp                      [strict(1), left, group(arith)]

  syntax Exp ::= "if" Exp "then" Exp "else" Exp    [strict(1)]

  syntax Exp ::= "[" Exps "]" [strict, overload(list)]
               | "head" | "tail" | "null?"
               | "[" Exps "|" Exp "]"
  syntax Val ::= "[" Vals "]" [overload(list)]

  syntax ConstructorName
  syntax Exp ::= ConstructorName
               | ConstructorName "(" Exps ")" [prefer, klabel(constructor)]
  syntax Val ::= constructorValue(ConstructorName, Vals)

  syntax Exp ::= "fun" Cases
               | Exp Exp                           [strict, left]
  syntax Case  ::= Exp "->" Exp
// NOTE: The binder attribute above is the only difference between this
// module and the syntax module of environment-based FUN.  We need
// to fix a bug in order to import modules and override the attributes
// of operations.
  syntax Cases ::= List{Case, "|"}

  syntax Exp ::= "let" Bindings "in" Exp
               | "letrec" Bindings "in" Exp                 [prefer]
  syntax Binding  ::= Exp "=" Exp
  syntax Bindings ::= List{Binding,"and"}

  syntax Val ::= "cons" | "ref" | consValue(Val)
  syntax Exp ::= "&" Name
               | "@" Exp                           [strict]
               | Exp ":=" Exp                      [strict]
               | Exp ";" Exp                       [strict(1), right]

  syntax Val ::= "callcc"
  syntax Exp ::= "try" Exp "catch" "(" Name ")" Exp
  syntax Name ::= "throw" [token]

  syntax Exp ::= "datatype" Type "=" TypeCases Exp

  syntax TypeVar
  syntax TypeVars ::= List{TypeVar,","} [overload(types)]

  syntax TypeName
  syntax Type ::= "int" | "bool" | "string"
                | Type "-->" Type                            [right]
                | "(" Type ")"                             [bracket]
                | TypeVar
                | TypeName             [klabel(TypeName), avoid]
                | Type TypeName   [symbol(Type-TypeName)]
                | "(" Types ")" TypeName                    [prefer]
  syntax Types ::= List{Type,","} [overload(types)]
  syntax Types ::= TypeVars

  syntax TypeCase ::= ConstructorName
                    | ConstructorName "(" Types ")"
  syntax TypeCases ::= List{TypeCase,"|"}

  syntax priority @__FUN-UNTYPED-COMMON
                > ___FUN-UNTYPED-COMMON
                > arith
                > _:=__FUN-UNTYPED-COMMON
                > let_in__FUN-UNTYPED-COMMON
                  letrec_in__FUN-UNTYPED-COMMON
                  if_then_else__FUN-UNTYPED-COMMON
                > _;__FUN-UNTYPED-COMMON
                > fun__FUN-UNTYPED-COMMON
                > datatype_=___FUN-UNTYPED-COMMON
endmodule

module FUN-UNTYPED-MACROS
  imports FUN-UNTYPED-COMMON

  rule P1 P2 -> E => P1 -> fun P2 -> E                       [anywhere]
  rule F P = E => F = fun P -> E                             [anywhere]

  rule [E1,E2,Es:Exps|T] => [E1|[E2,Es|T]]                   [anywhere]

//  rule 'TypeName(Tn:TypeName) => (.TypeVars) Tn
  rule `Type-TypeName`(T:Type, Tn:TypeName) => (T) Tn

  syntax Name ::= "$h" [token] | "$t" [token]
  rule head => fun [$h|$t] -> $h
  rule tail => fun [$h|$t] -> $t
  rule null? => fun [.Exps] -> true | [$h|$t] -> false

  syntax Name ::= "$k" [token] | "$v" [token]
  rule try E catch(X) E'
    => callcc (fun $k -> (fun throw -> E)(fun X -> $k E'))

  rule datatype _T = _TCs E => E

  syntax Exp ::= "mu" Case

endmodule


module FUN-UNTYPED-SYNTAX
  imports FUN-UNTYPED-COMMON
  imports BUILTIN-ID-TOKENS

  syntax Name ::= r"[a-z][_a-zA-Z0-9]*"            [token, prec(2)]
                | #LowerId                         [token]
  syntax ConstructorName ::= #UpperId              [token]
  syntax TypeVar  ::= r"['][a-z][_a-zA-Z0-9]*"     [token]
  syntax TypeName ::= Name                         [token]
endmodule

module FUN-UNTYPED
  imports FUN-UNTYPED-COMMON
  imports FUN-UNTYPED-MACROS
  imports DOMAINS

  //imports PATTERN-MATCHING

  configuration <T color="yellow">
                  <k color="green"> $PGM:Exp </k>
                  <store color="white"> .Map </store>
                </T>

  syntax Val ::= Int | Bool | String | Name
  syntax Exp ::= Val
  syntax Exps ::= Vals
  syntax KResult ::= Val
  syntax Exps ::= Names
  syntax Vals ::= Names

  rule I1 * I2 => I1 *Int I2
  rule I1 / I2 => I1 /Int I2 requires I2 =/=K 0
  rule I1 % I2 => I1 %Int I2 requires I2 =/=K 0
  rule I1 + I2 => I1 +Int I2
  rule S1 ^ S2 => S1 +String S2
  rule I1 - I2 => I1 -Int I2
  rule - I => 0 -Int I
  rule I1 < I2 => I1 <Int I2
  rule I1 <= I2 => I1 <=Int I2
  rule I1 > I2 => I1 >Int I2
  rule I1 >= I2 => I1 >=Int I2
  rule V1:Val == V2:Val => V1 ==K V2
  rule V1:Val != V2:Val => V1 =/=K V2
  rule ! T => notBool(T)
  rule true  && E => E
  rule false && _ => false
  rule true  || _ => true
  rule false || E => E

  rule if  true then E else _ => E
  rule if false then _ else E => E

  rule isVal(cons) => true
  rule cons V:Val => consValue(V)
  rule consValue(V:Val) [Vs:Vals] => [V,Vs]

  syntax Val ::= ConstructorName

  // Constructor compatibility: preserve source patterns and evaluate arguments
  // using a separate runtime value, without overloaded strict cooling.
  syntax KItem ::= buildConstructor(ConstructorName)
  rule C:ConstructorName(Es:Exps) => Es ~> buildConstructor(C)
  rule Vs:Vals ~> buildConstructor(C) => constructorValue(C,Vs)

  syntax Val ::= function(Cases)
  rule fun Cs:Cases => function(Cs)

  syntax Name ::= freshName(Int)    [freshGenerator, function]
  syntax Name ::= String2Name(String) [function, total, hook(STRING.string2token)]
  rule freshName(I:Int) => String2Name("#" +String Int2String(I))

  rule (.K => getMatching(P, V)) ~> function(P->_ | _) V:Val
  rule matchResult(M:Map) ~> function(_->E | _) _ => subst(E,M)
  rule (matchFailure => .K) ~> function((_->_ | Cs:Cases => Cs)) _
//  rule (fun P->E | _) V:Val => E[getMatching(P,V)]  when isMatching(P,V)
//  rule (fun (P->_ | Cs:Cases => Cs)) V:Val  when notBool isMatching(P,V)

  rule let Bs in E => ((fun [names(Bs)] -> E) [exps(Bs)])

  // changed because of parsing error
  //rule mu X:Name -> E => E[(mu X -> E) / X]
  rule mu X:Name -> E => subst(E, X |-> (mu X -> E))
  rule letrec F:Name = E in E' => let F = (mu F -> E) in E'

  syntax Exp ::= letrecs(Bindings, Exp)  [function]
               | "letrecLoc"
               | letrecAssign(Exps, Exps)  [strict]
  syntax Exps ::= letrecLocs(Names)  [function]
  syntax Map ::= letrecDerefs(Names)  [function]
  rule letrec B1:Binding and B2:Binding and Bs:Bindings in E
    => letrecs(B1 and B2 and Bs, E)
  rule letrecs(Bs, E)
    => ((fun [names(Bs)]
           -> (letrecAssign(names(Bs), substituteExps(exps(Bs), letrecDerefs(names(Bs))))
               ; subst(E, letrecDerefs(names(Bs)))))
        [letrecLocs(names(Bs))])
  rule letrecLocs(.Names) => .Exps
  rule letrecLocs(_:Name, Xs:Names) => letrecLoc, letrecLocs(Xs)
  rule letrecDerefs(.Names) => .Map
  rule letrecDerefs(X:Name, Xs:Names) => (X |-> (@ X)) letrecDerefs(Xs)
  rule <k> letrecLoc => !_L:Int ...</k>
  rule <k> letrecAssign((L:Int, Ls:Vals), (V:Val, Vs:Vals)) => letrecAssign(Ls, Vs) ...</k>
       <store>... .Map => L |-> V ...</store>
  rule letrecAssign(.Vals, .Vals) => 0
  rule subst((letrec B1:Binding and B2:Binding and Bs:Bindings in E), M)
    => subst(letrecs(B1 and B2 and Bs, E), M)
  rule subst(letrecAssign(A:Exps, B:Exps), M)
    => letrecAssign(substituteExps(A, M), substituteExps(B, M))
  rule namesIn(letrecAssign(A:Exps, B:Exps)) => namesInExps(A) namesInExps(B)

//  rule <k> & X => L ...</k>  <env>... X |-> L </env>
  rule isVal(ref) => true
  rule <k> ref V:Val => !L:Int ...</k> <store>... .Map => !L |-> V ...</store>
  rule <k> @ L:Int => V:Val ...</k>  <store>... L |-> V ...</store>
  rule <k> L:Int := V:Val => V ...</k>  <store>... L |-> (_=>V) ...</store>
  rule _V:Val; E => E

  syntax Val ::= cc(K)
  rule isVal(callcc) => true
  rule <k> (callcc V:Val => V cc(K)) ~> K </k>
  rule <k> cc(K) V:Val ~> _ => V ~> K </k>

  syntax Names ::= names(Bindings)  [function]
  rule names(.Bindings) => .Names
  rule names(X:Name=_ and Bs) => X,names(Bs)

  syntax Exps ::= exps(Bindings)  [function]
  rule exps(.Bindings) => .Exps
  rule exps(_:Name=E and Bs) => E,exps(Bs)

  /* Extra kore stuff */
  syntax KResult ::= Vals
  syntax Exps ::= Names

  /* Matching */
  syntax MatchResult ::= getMatching(Exp, Val)                      [function]
                       | getMatchingAux(Exps, Vals)                 [function]
                       | mergeMatching(MatchResult, MatchResult)    [function]
                       | matchResult(Map)
                       | "matchFailure"

  rule getMatching(C:ConstructorName(Es:Exps), constructorValue(C,Vs:Vals)) => getMatchingAux(Es, Vs)
  rule getMatching([Es:Exps], [Vs:Vals])                   => getMatchingAux(Es, Vs)
  rule getMatching(C:ConstructorName, C) => matchResult(.Map)
  rule getMatching(B:Bool, B)            => matchResult(.Map)
  rule getMatching(I:Int, I)             => matchResult(.Map)
  rule getMatching(S:String, S)          => matchResult(.Map)
  rule getMatching(N:Name, V:Val) => matchResult(N |-> V)
  rule getMatching(_, _) => matchFailure        [owise]

  rule getMatchingAux((E:Exp, Es:Exps), (V:Val, Vs:Vals)) => mergeMatching(getMatching(E, V), getMatchingAux(Es, Vs))
  rule getMatchingAux(.Exps, .Vals)                       => matchResult(.Map)
  rule getMatchingAux(_, _) => matchFailure     [owise]

  rule mergeMatching(matchResult(M1:Map), matchResult(M2:Map)) => matchResult(M1 M2)
    requires intersectSet(keys(M1), keys(M2)) ==K .Set
  //rule mergeMatching(_, _) => matchFailure      [owsie]
  rule mergeMatching(matchResult(_:Map), matchFailure) => matchFailure
  rule mergeMatching(matchFailure, matchResult(_:Map)) => matchFailure
  rule mergeMatching(matchFailure, matchFailure)       => matchFailure

  rule getMatching([H:Exp | T:Exp], [V:Val, Vs:Vals])
    => getMatchingAux((H, T), (V, [Vs]))

  // Capture-avoiding simultaneous substitution for pattern-binding FUN.
  // Pattern variables are alpha-renamed before descending into each case body.
  syntax Exp ::= subst(Exp, Map) [function]
  syntax Exps ::= substituteExps(Exps, Map) [function]
  syntax Cases ::= substituteCases(Cases, Map) [function]
  syntax Case ::= substituteCase(Exp, Exp, Map, Map) [function]
  syntax Set ::= namesIn(Exp) [function]
               | namesInExps(Exps) [function]
               | namesInCases(Cases) [function]
               | namesInMap(Map) [function]
  syntax Map ::= renamePattern(Set, Set, Int) [function]
  syntax Name ::= unusedName(Set, Int) [function]
  rule unusedName(A, N) => String2Name("zzFresh" +String Int2String(N))
    requires notBool (String2Name("zzFresh" +String Int2String(N)) in A)
  rule unusedName(A, N) => unusedName(A, N +Int 1)
    requires String2Name("zzFresh" +String Int2String(N)) in A
  rule renamePattern(.Set, _, _) => .Map
  rule renamePattern(SetItem(X:Name) XS, A, N)
    => (X |-> unusedName(A,N)) renamePattern(XS, A SetItem(unusedName(A,N)), N +Int 1)
  rule namesInMap(.Map) => .Set
  rule namesInMap((_:Name |-> E:Exp) M) => namesIn(E) namesInMap(M)
  rule namesIn(X:Name) => SetItem(X)
  rule namesIn(_) => .Set [owise]
  rule namesInExps(.Exps) => .Set
  rule namesInExps(E:Exp, Es:Exps) => namesIn(E) namesInExps(Es)
  rule namesInCases(.Cases) => .Set
  rule namesInCases(P -> E | Cs:Cases) => namesIn(P) namesIn(E) namesInCases(Cs)
  rule subst(X:Name,M) => {M[X]}:>Exp requires X in_keys(M)
  rule subst(X:Name,M) => X requires notBool (X in_keys(M))
  rule subst(E:Exp,_:Map) => E [owise]
  rule substituteExps(.Exps, _) => .Exps
  rule substituteExps((E:Exp, Es:Exps), M) => subst(E,M), substituteExps(Es,M)
  rule substituteCases(.Cases, _) => .Cases
  rule substituteCases((P -> E | Cs:Cases), M)
    => substituteCase(P,E,M,renamePattern(namesIn(P), namesIn(P) namesIn(E) namesInMap(M) keys(M), 0)) | substituteCases(Cs,M)
  rule substituteCase(P,E,M,R) => subst(P,R) -> subst(subst(E,R),M)
  rule subst((fun Cs:Cases),M) => fun substituteCases(Cs,M)
  rule namesIn(fun Cs:Cases) => namesInCases(Cs)
  rule subst(function(Cs:Cases),M) => function(substituteCases(Cs,M))
  rule namesIn(function(Cs:Cases)) => namesInCases(Cs)
  rule subst([Es:Exps],M) => ([substituteExps(Es,M)])
  rule namesIn([Es:Exps]) => namesInExps(Es)
  rule subst(C:ConstructorName(Es:Exps),M) => C(substituteExps(Es,M))
  rule namesIn(C:ConstructorName(Es:Exps)) => namesInExps(Es)
  rule namesIn(constructorValue(_,Vs)) => namesInExps(Vs)
  rule subst((mu P -> E),M) => mu substituteCase(P,E,M,renamePattern(namesIn(P), namesIn(P) namesIn(E) namesInMap(M) keys(M), 0))
  rule namesIn(mu P -> E) => namesIn(P) namesIn(E)
  // Normalize let to pattern application before performing substitution.
  rule subst((let Bs:Bindings in E),M) => subst(((fun [names(Bs)] -> E) [exps(Bs)]),M)
  rule subst((letrec F:Name = E in E'),M) => subst((let F = (mu F -> E) in E'),M)
  rule namesIn(let Bs:Bindings in E) => namesInExps(exps(Bs)) namesInExps(names(Bs)) namesIn(E)
  rule namesIn(letrec Bs:Bindings in E) => namesInExps(exps(Bs)) namesInExps(names(Bs)) namesIn(E)
  rule subst((A:Exp * B:Exp),M) => subst(A,M) * subst(B,M)
  rule namesIn(A:Exp * B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp / B:Exp),M) => subst(A,M) / subst(B,M)
  rule namesIn(A:Exp / B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp % B:Exp),M) => subst(A,M) % subst(B,M)
  rule namesIn(A:Exp % B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp + B:Exp),M) => subst(A,M) + subst(B,M)
  rule namesIn(A:Exp + B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp ^ B:Exp),M) => subst(A,M) ^ subst(B,M)
  rule namesIn(A:Exp ^ B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp - B:Exp),M) => subst(A,M) - subst(B,M)
  rule namesIn(A:Exp - B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp < B:Exp),M) => subst(A,M) < subst(B,M)
  rule namesIn(A:Exp < B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp <= B:Exp),M) => subst(A,M) <= subst(B,M)
  rule namesIn(A:Exp <= B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp > B:Exp),M) => subst(A,M) > subst(B,M)
  rule namesIn(A:Exp > B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp >= B:Exp),M) => subst(A,M) >= subst(B,M)
  rule namesIn(A:Exp >= B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp == B:Exp),M) => subst(A,M) == subst(B,M)
  rule namesIn(A:Exp == B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp != B:Exp),M) => subst(A,M) != subst(B,M)
  rule namesIn(A:Exp != B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp && B:Exp),M) => subst(A,M) && subst(B,M)
  rule namesIn(A:Exp && B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp || B:Exp),M) => subst(A,M) || subst(B,M)
  rule namesIn(A:Exp || B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp := B:Exp),M) => subst(A,M) := subst(B,M)
  rule namesIn(A:Exp := B:Exp) => namesIn(A) namesIn(B)
  rule subst((A:Exp ; B:Exp),M) => subst(A,M) ; subst(B,M)
  rule namesIn(A:Exp ; B:Exp) => namesIn(A) namesIn(B)
  rule subst((- A:Exp),M) => - subst(A,M)
  rule namesIn(- A:Exp) => namesIn(A)
  rule subst((! A:Exp),M) => ! subst(A,M)
  rule namesIn(! A:Exp) => namesIn(A)
  rule subst((@ A:Exp),M) => @ subst(A,M)
  rule namesIn(@ A:Exp) => namesIn(A)

  rule subst((A:Exp B:Exp),M) => subst(A,M) subst(B,M)
  rule namesIn(A:Exp B:Exp) => namesIn(A) namesIn(B)
  rule subst((if A then B else C),M) => if subst(A,M) then subst(B,M) else subst(C,M)
  rule namesIn(if A then B else C) => namesIn(A) namesIn(B) namesIn(C)
  rule subst([Es:Exps | E:Exp],M) => ([substituteExps(Es,M) | subst(E,M)])
  rule namesIn([Es:Exps | E:Exp]) => namesInExps(Es) namesIn(E)
endmodule
