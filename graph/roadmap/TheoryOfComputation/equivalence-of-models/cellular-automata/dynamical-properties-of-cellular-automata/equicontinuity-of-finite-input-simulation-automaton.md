# Equicontinuity of the finite-input simulation automaton

For the [finite-input simulation automaton $G_{\langle i\rangle}$](finite-input-simulation-cellular-automaton.md):

1. if $M_i$ halts on every finite input, then $G_{\langle i\rangle}$ is sensitive to initial conditions;
2. if $M_i$ has a finite input on which it does not halt, then $G_{\langle i\rangle}$ has an equicontinuous point;
3. every equicontinuous point has a valid $\tau_i$-tiling, contains exactly one $\alpha_i$, and has a finite consecutive word of nonblank symbols immediately to the right of $\alpha_i$ that encodes a nonhalting computation of $M_i$.

Thus $G_{\langle i\rangle}$ has an equicontinuous point exactly when $M_i$ has a finite nonhalting input.

## Proof sketch

The extra rules of $G_{\langle i\rangle}$ only turn additional solid cells into $0$, so the necessary conditions for equicontinuity of $G_{\tau_i}$ remain. A finite nonhalting input gives a valid infinite space-time tiling; slowing the head makes arbitrarily large centered square obstacles whose right boundary contains no nonblank symbol, so conservative erosion protects their cores. Conversely, if the nonblank word to the right of $\alpha_i$ were infinite, finite perturbations would let liquid particles infiltrate toward a fixed position, contradicting equicontinuity.

## Remarks

Lemma 6 of the source says that $M_i$ "halts on any input" in its first clause and "doesn't halt on all inputs" in its second. The two clauses are read as the complementary conditions "halts on every finite input" and "has a finite nonhalting input".

## Depends on

- [Sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md)

## Proof depends on

- [The finite-input simulation automaton $G_{\langle i\rangle}$](finite-input-simulation-cellular-automaton.md)
- [The conservative-erosion automaton detects tileability](conservative-erosion-automaton-detects-tileability.md)

## Sources

- M. Sablik and G. Theyssier, "Topological dynamics of cellular automata: dimension matters", *Theory of Computing Systems* 48(3):693–714, 2011 (published online 2010), doi:10.1007/s00224-010-9255-x; read in arXiv:0811.2731v2: Lemma 6 and its proof.
