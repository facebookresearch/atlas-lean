# Three-slot CNF formulas and their framed binary code for Min-UnCut inputs

A three-slot CNF formula is a finite list of clauses, each an ordered triple of literals over variables named by natural numbers; the Min-UnCut reductions read it as a binary word in which every number is framed.

**Formulas.** A *literal* is a pair of a variable name $a \in \mathbb{N}$ and a sign, positive or negative. Under an assignment $\beta : \mathbb{N} \to \{0, 1\}$ a positive literal with name $a$ is true when $\beta(a) = 1$, and a negative one when $\beta(a) = 0$. A *clause* is an ordered triple of literals; the three literals may repeat, and so may their variable names. A clause is true under $\beta$ when at least one of its three literals is. A *formula* is a finite list of clauses, possibly empty. It is *satisfiable* if some assignment makes every clause true; the empty formula is satisfiable.

**Framed code.** For a bit string $s = b_1 b_2 \cdots b_m$ let $\operatorname{frame}(s) = 1 b_1\, 1 b_2 \cdots 1 b_m\, 0$, so that $\operatorname{frame}$ of the empty string is the single bit $0$. For a natural number $a$ let $\operatorname{nm}(a)$ be $\operatorname{frame}$ of the canonical binary digits of $a$, least significant digit first, ending in $1$ and empty for $a = 0$; thus $\operatorname{nm}(0) = 0$. The code of a literal with name $a$ is its sign bit, $1$ for a positive literal and $0$ for a negative one, followed by $\operatorname{nm}(a)$. The code $c(C)$ of a clause $C$ is the concatenation of the codes of its first, second and third literals. The code of a formula with clauses $C_1, \dots, C_m$ is

$$
1\, c(C_1)\, 1\, c(C_2) \cdots 1\, c(C_m)\, 0,
$$

with a leading $1$ before each clause and a final $0$; the empty formula has code $0$. Write $\operatorname{bits}(\varphi)$ for this code and $|\operatorname{bits}(\varphi)|$ for its length. The input of the reductions below is the code of a pair $(K, \varphi)$ of a natural number and a formula, namely $\operatorname{nm}(K)$ followed by $\operatorname{bits}(\varphi)$.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the structures `Literal`, `Formula` and `Formula.Satisfiable`, and the functions `frame`, `nameBits`, `literalBits`, `clauseBits`, `clausesBits`, `formulaBits` and `inputBits`, in the challenge file [lean/ComparatorChallenges/MinUncut.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MinUncut.lean#L14-L58) and [its input code](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MinUncut.lean#L93-L96).
