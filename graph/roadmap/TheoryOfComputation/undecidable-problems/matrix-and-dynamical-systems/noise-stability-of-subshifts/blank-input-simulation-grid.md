# Reconstruction of the nonhalting blank-input simulation

Let $M$ be a Turing machine that does not halt on empty input, and let $X_{P_1(M)}$ be the planar Robinson simulation in which only halting can start the blue–green regime. At simulation scale $n\geq1$, take $G_n$ to be the sites outside all red squares through scale $n$, in the aligned macro-tile structure, and write $\rho_n$ for its density. With

$$
p_n=4^{n+1},\qquad C_n=2^{2n+1}-1,
$$

$X_{P_1(M)}$ is $\rho_n$-almost $p_n$-periodic with $C_n$-reconstruction for this grid.

## Proof idea

Proposition 5.2 aligns and orients the enhanced Robinson macro-tiles away from their grid. In Lemma 5.3 the grid is enlarged to leave out everything outside the red squares. Inside those squares the deterministic blank-input computation is fixed.

## Depends on

- [Finite tile rules for the two blank-input simulations](robinson-blank-input-simulations.md)
- [The halting set](../../../degrees-and-hierarchies/turing-reducibility/halting-set.md)
- [Local reconstruction off a periodic grid](reconstruction-off-a-grid.md)

## Proof depends on

- [Alignment inside a clear enhanced Robinson patch](alignment-of-enhanced-robinson-macrotiles.md)

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, §5.1.2, Proposition 5.2 and Lemma 5.3.
- L. Gayral and M. Sablik, [“On the Besicovitch-Stability of Noisy Random Tilings”](https://doi.org/10.1214/23-EJP917), *Electronic Journal of Probability* 28 (2023), paper 25, Proposition 7.8 (enhanced Robinson alignment).
