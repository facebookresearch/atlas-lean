# Renaming the inputs commutes with integral coordinate construction

Let $p$ be prime, $I,J$ sets, and $u:I\to J$ any function. For $\Phi\in\mathbb Z[T_i:i\in I]$, write $u_*\Phi$ for substitution of $T_{u(i)}$ for $T_i$. Let $P_n(\Phi)$ be the $n$th polynomial of the [universal integral family](universal-integral-family.md) obtained by applying $\Phi$ to the ghosts of the inputs. For every $n\ge0$,

$$P_n(u_*\Phi)=(u\times\mathrm{id}_{\mathbb N})_*P_n(\Phi).$$

The right-hand substitution sends $X_{i,j}$ to $X_{u(i),j}$: it changes the input label but keeps the coordinate number $j$. Input labels may be identified; $u$ need not be injective.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [wittStructureInt_rename](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/StructurePolynomial.lean#L333 "wittStructureInt_rename").
