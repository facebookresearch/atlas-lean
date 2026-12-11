# Derivations parametrize the lifts of a fixed reduction

Let $R\to A\xrightarrow{u}B$ be a tower of unital algebra maps with $R,A$ commutative semirings and $B$ a commutative ring. Use the composite for the $R$-algebra structure on $B$. Fix an ideal $I\subseteq B$ with $I^2=0$, write $q:B\to B/I$ for the quotient, and give $I$ its $A$-action through $u$. There is a bijection of sets

$$ \operatorname{Der}_R(A,I)\ \simeq\ \{f:A\to B\text{ an }R\text{-algebra map}\mid q\circ f=q\circ u\}. $$

It sends $D$ to $a\mapsto u(a)+D(a)$; its inverse sends $f$ to the ideal-valued map $a\mapsto f(a)-u(a)$. The reduction being lifted is $q\circ u$, so one lift, $u$, is already given.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 17.28.11 (Tag 01UP), statement and proof](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/modules.tex#L5007-L5051), for the addition and subtraction formulas relative to a chosen section; the pinned bijection concerns lifts of the reduction of a fixed algebra map.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [proof of Lemma 10.148.3 (Tag 00UO)](https://stacks.math.columbia.edu/tag/00UO), for the comparison of two ring maps in a square-zero thickening: the two universal maps differ by the universal derivation. The cited lemma characterizes formal unramifiedness, not the general bijection here.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [derivationToSquareZeroEquivLift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/ToSquareZero.lean#L115 "derivationToSquareZeroEquivLift").
