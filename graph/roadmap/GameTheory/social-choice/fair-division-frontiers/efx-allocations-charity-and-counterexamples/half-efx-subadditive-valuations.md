# One-half EFX exists for subadditive valuations

Let there be a finite nonempty set of agents and a finite set of indivisible goods. Each agent has a monotone valuation $v_i$ with $v_i(\varnothing)=0$ and $v_i(S\cup T)\le v_i(S)+v_i(T)$. There is an allocation $X$ that assigns every good and satisfies $v_i(X_i)\ge \tfrac12 v_i(X_j\setminus\{g\})$ for all agents $i,j$ and every $g\in X_j$.

## Proof sketch

Keep a partial $\tfrac12$-EFX allocation and eliminate envy cycles by rotating bundles. Rotations do not lower anyone's value for their own bundle or change the collection of bundles, so the $\tfrac12$-EFX inequalities persist (Lemma 6.1). Tentatively give a pool good $g$ to an unenvied agent $j$. If this causes agent $i$ to violate $\tfrac12$-EFX towards $j$, then $v_i(X_j)\le v_i(X_i)$ before the move. By monotonicity and subadditivity, $2v_i(X_i)<v_i(X_j\cup\{g\})\le v_i(X_j)+v_i(\{g\})$, so $v_i(\{g\})>v_i(X_i)$. Give $g$ to $i$ alone instead and put $i$'s old bundle back in the pool. Comparisons made by $i$ cannot worsen, and removing the only good from $i$'s new bundle leaves value zero.

The sum of own-bundle values never falls. A round that leaves that sum unchanged removes a good from the pool without returning a bundle. There are only finitely many partial allocations, so this lexicographic progress forces the pool to become empty.

## Depends on

- [Is Approx EFX](is-approx-efx.md)
- [Is Complete](is-complete.md)
- [Valuation Profile](valuation-profile.md)
- [Partial Allocation](partial-allocation.md)

## Proof depends on

- [Exists clears](../../envy-free-division-protocols/exists-clears.md)
- [Value le](../../envy-free-division-protocols/value-le.md)

## Informally uses

- [Envy-cycle rotation preserves EFX and weakly improves every agent](envy-cycle-rotation-preserves-efx.md)

## Sources

- B. Plaut, T. Roughgarden, "Almost Envy-Freeness with General Valuations", SODA 2018; SIAM Journal on Discrete Mathematics 34(2) (2020); numbering of arXiv:1707.04769v3: §2, and §6, Lemma 6.1, Algorithm 3 and Theorem 6.1 (pp. 22–24).
