# Werner: entangled states admitting a local hidden-variable model

Werner introduced the two-qudit states invariant under all $U \otimes U$ and showed that some of them are entangled yet admit a local hidden-variable model for all pairs of local projective measurements, so entanglement does not imply Bell nonlocality for such measurements.

**Theorem (Werner, 1989).** For $d \ge 2$ let $F$ be the swap operator on $\mathbb{C}^d \otimes \mathbb{C}^d$ and, for $\phi \in [-1, 1]$,

$$
W_\phi = \frac{1}{d^3 - d}\bigl((d - \phi)\, I + (d\phi - 1)\, F\bigr),
$$

the unique density operator invariant under all $U \otimes U$ with $\mathrm{tr}(W_\phi F) = \phi$. Then $W_\phi$ is separable if and only if $\phi \ge 0$. Moreover, the state

$$
W = \frac{d+1}{d^3}\, I - \frac{1}{d^2}\, F = W_{\phi_d}, \qquad \phi_d = \frac{d+1}{d^2} - 1 \in (-1, 0),
$$

is entangled and admits a local hidden-variable model for all pairs of projective measurements. For $d = 2$, $\phi_2 = -1/4$ and $W = \frac12 |\psi^-\rangle\langle\psi^-| + \frac12 \cdot \frac{I}{4}$, the singlet mixed with white noise at weight $1/2$. Precisely: let $\Lambda$ be the unit sphere of $\mathbb{C}^d$ with the unitarily invariant probability measure $\mu$. For a projective measurement $\{P_a\}$ on the first factor set $p_A(a \mid P, \lambda) = \langle \lambda | P_a | \lambda \rangle$. For a projective measurement $\{Q_b\}$ on the second factor fix a refinement into rank-one projectors $|e_j\rangle\langle e_j|$ with each $j$ assigned to the outcome $b(j)$ whose projector contains $|e_j\rangle$, and set $p_B(b \mid Q, \lambda) = 1$ if $b = b(j^*)$ for the index $j^*$ minimizing $|\langle e_j | \lambda \rangle|^2$ (ties, a $\mu$-null set, broken by a fixed rule) and $0$ otherwise. These response functions are nonnegative and normalized for each $\lambda$, and

$$
\mathrm{tr}\bigl(W (P_a \otimes Q_b)\bigr) = \int_\Lambda p_A(a \mid P, \lambda)\, p_B(b \mid Q, \lambda)\, d\mu(\lambda)
$$

for all projective measurements and all outcomes $a, b$. The model is not claimed for general POVMs.

## Expansion

The values follow from $\mathrm{tr}\, I = d^2$, $\mathrm{tr} F = d$ and $F^2 = I$: $\mathrm{tr}(W F) = (d+1)/d^2 - 1$, and substituting $\phi_d$ in $W_\phi$ recovers the coefficients $(d+1)/d^3$ and $-1/d^2$. Separability for $\phi \ge 0$ follows by twirling a product state $|x\rangle|y\rangle$ with $|\langle x|y\rangle|^2 = \phi$ over $U \otimes U$; entanglement for $\phi < 0$ follows from the partial transpose. For the model it suffices, by coarse-graining, to treat rank-one projective measurements on both sides, since a coarse-grained outcome probability is the sum of refined ones on each side. By unitary invariance of $W$ and $\mu$, the joint probability $\mathrm{tr}(W(|f\rangle\langle f| \otimes |e_j\rangle\langle e_j|))$ depends only on $|\langle f|e_j\rangle|^2$, and the corresponding integral of $|\langle f|\lambda\rangle|^2$ over the region where $|\langle e_j|\lambda\rangle|^2$ is the smallest of the $d$ overlaps is computed from the distribution of the overlaps $(|\langle e_1|\lambda\rangle|^2, \dots, |\langle e_d|\lambda\rangle|^2)$, uniform on the probability simplex; both sides equal $(d+1)/d^3 - |\langle f|e_j\rangle|^2/d^2$.

Key unstated prerequisites needed before this node is ready for formalization:

- The commutant of $\{U \otimes U\}$, twirling onto Werner states, and their separability criterion.
- Integration over the unit sphere of $\mathbb{C}^d$ against the unitarily invariant measure, including the uniform distribution of the overlaps with an orthonormal basis on the simplex.
- Local hidden-variable models for projective measurements, with refinement and coarse-graining of outcomes.

## Depends on

- [Peres PPT necessary condition](../peres-ppt-necessary-condition.md)
- [Bell's 1964 inequality for perfectly anticorrelated hidden variables](../../quantum-foundations/states-and-measurements-on-operator-algebras/bell-1964-inequality.md)

## Proof depends on

- [Peres PPT necessary condition](../peres-ppt-necessary-condition.md)

## Sources

- R. F. Werner, “Quantum states with Einstein-Podolsky-Rosen correlations admitting a hidden-variable model”, *Physical Review A* 40(8) (1989), 4277–4281, [doi:10.1103/physreva.40.4277](https://doi.org/10.1103/physreva.40.4277) (the $U \otimes U$-invariant states and their separability criterion, and the explicit hidden-variable model for the entangled example state $W$ above).
