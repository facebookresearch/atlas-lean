# Adding an ideal-valued derivation to an algebra map

Let $R\to A\xrightarrow{u}B$ be a tower of unital algebra maps with $R,A$ commutative semirings and $B$ a commutative ring. Use the composite for the $R$-algebra structure on $B$. Fix an ideal $I\subseteq B$ with $I^2=0$, write $q:B\to B/I$ for the quotient, and give $I$ its $A$-action through $u$. For an $R$-derivation $D:A\to I$, the formula

$$ a\longmapsto u(a)+D(a) $$

defines an $R$-algebra homomorphism $A\to B$. The addition is taken in $B$ using the inclusion of $I$.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 17.28.11 (Tag 01UP), statement and proof](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/modules.tex#L5007-L5051), for the construction adding a derivation to an existing section and its multiplicativity, in the setting of sheaves of commutative rings. The pinned construction uses a fixed map of a tower with semiring coefficients.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [liftOfDerivationToSquareZero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/ToSquareZero.lean#L80 "liftOfDerivationToSquareZero").
