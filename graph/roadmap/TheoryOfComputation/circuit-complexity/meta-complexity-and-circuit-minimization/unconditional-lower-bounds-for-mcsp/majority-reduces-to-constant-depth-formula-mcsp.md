# Constant-depth formula minimization is hard for majority

For every depth $d\ge2$, majority reduces to minimizing depth-$d$ formula size by non-uniform $\mathrm{AC}^0$ truth-table reductions. Hence $(\mathrm{AC}^0_d)$-MCSP is not in $\mathrm{AC}^0[p]$ for any prime $p$.

**Theorem (Ilango).** Let $d\ge2$. Then $\mathrm{MAJORITY}\le^{\mathrm{AC}^0}_{tt}(\mathrm{AC}^0_d)\text{-MCSP}$, that is, a non-uniform family of polynomial-size $\mathrm{AC}^0$ truth-table oracle circuits computes [majority](../../../complexity-classes/time-and-space-complexity-classes/majority-dec.md) with oracle access to [$(\mathrm{AC}^0_d)$-MCSP](depth-d-formula-size-and-ac0d-mcsp.md). Consequently, for every prime $p$, $(\mathrm{AC}^0_d)\text{-MCSP}\notin\mathrm{AC}^0[p]$.

Here an $\mathrm{AC}^0$ truth-table oracle circuit on $x_1,\dots,x_n$ is a circuit whose inputs are $x_1,\dots,x_n$ and the constants $0$ and $1$, with NOT gates, AND and OR gates of unbounded fan-in, and oracle gates, in which no directed path joins two oracle gates; an $(\mathrm{AC}^0_d)$-MCSP oracle gate reads a string $T$ on some of its input wires and a number $s$ written in binary on the others, and outputs $1$ exactly when $(T,s)$ belongs to $(\mathrm{AC}^0_d)$-MCSP. The circuits of the family have constant depth, the depth being the largest number of gates on a path from an input to the output, and polynomially many wires; $\mathrm{AC}^0[p]$ is the class of [problems decided by constant-depth polynomial-size circuits with mod-$p$ gates](../../../complexity-classes/time-and-space-complexity-classes/ac0-mod.md).

## Remarks

The source's claims beyond the statement above. Ilango (Section 1.3) notes that this reduction needs the exact minimum formula size, whereas, as far as he knows, the earlier reductions to MCSP and its variants still work when given only close approximations of the minimum size.

## Depends on

- [Depth-$d$ formula size and the problem $(\mathrm{AC}^0_d)$-MCSP](depth-d-formula-size-and-ac0d-mcsp.md)
- [The majority language](../../../complexity-classes/time-and-space-complexity-classes/majority-dec.md)
- [The class $\mathsf{AC}^0$](../../../complexity-classes/time-and-space-complexity-classes/ac0.md)
- [The class $\mathsf{AC}^0[m]$](../../../complexity-classes/time-and-space-complexity-classes/ac0-mod.md)

## Proof depends on

- [Majority reduces to depth-$d$ formula minimization when formula size is Lipschitz](majority-reduction-when-formula-size-is-lipschitz.md)
- [Majority reduces to depth-$d$ formula minimization when formula size is not Lipschitz](majority-reduction-when-formula-size-is-not-lipschitz.md)
- [Razborov: majority is not in AC0[mod 2]](../../lower-bounds-for-restricted-circuits/razborov-majority-not-in-ac0-mod-two.md)
- [Smolensky's theorem: MOD_p is not in AC0[q]](../../lower-bounds-for-restricted-circuits/constant-depth-circuit-lower-bounds/smolensky-s-theorem-mod-q-is-not-in-ac0-p.md)

## Sources

- Rahul Ilango, "Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]", *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, LIPIcs 151, paper 34, https://doi.org/10.4230/LIPIcs.ITCS.2020.34 (Theorem 1.6 and Section 1.3; Section 2 for truth-table reductions; Theorem 4.1 and Section 4).
