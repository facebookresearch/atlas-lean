# Quantum foundations and gravitational state reduction

The mathematics behind quantum measurement puzzles and models of quantum state reduction: interaction-free measurement, the EPR–Bohm singlet correlations, the Ghirardi–Rimini–Weber model, the Newtonian interaction energy, the Diósi–Penrose energy and Schrödinger–Newton ground states.

- [Positivity of the Newtonian interaction energy](newtonian-interaction-energy-positive.md)
- [Diósi–Penrose gravitational self-energy of a superposition](diosi-penrose-gravitational-energy.md)
- [Elitzur–Vaidman interaction-free measurement](elitzur-vaidman-interaction-free-measurement.md)
- [EPR–Bohm spin-singlet correlation](epr-bohm-spin-singlet-correlation.md)
- [Ghirardi–Rimini–Weber spontaneous localization model](grw-spontaneous-localization-model.md)

## Schrödinger–Newton ground states

For particle mass $m>0$, gravitational constant $G$ and reduced Planck constant
$\hbar$, the Schrödinger–Newton equation couples a wave function $\psi$ to the
Newton potential of its own density:

$$
 i\hbar\,\partial_t\psi=-\frac{\hbar^2}{2m}\Delta\psi
 -Gm^2\big(|\psi|^2*|x|^{-1}\big)\psi.
$$

Here $t$ is time, $x\in\mathbb R^3$ and $*$ denotes spatial convolution.
For a stationary state $\psi(t,x)=e^{-iEt/\hbar}\phi(x)$, with energy $E$,
rescaling space, amplitude and energy leads to the Choquard problem below.
The ground-state theorem is mathematical; a role for such states in
gravitational state reduction is conjectural.

- [Choquard energy at fixed mass](choquard-energy.md)
- [Mass scaling of the Choquard infimum](choquard-infimum-scaling.md)
- [Hardy–Littlewood–Sobolev inequality for the Newton kernel](newton-kernel-hardy-littlewood-sobolev.md)
- [Symmetric decreasing rearrangement in three dimensions](symmetric-decreasing-rearrangement.md)
- [Riesz rearrangement inequality in three dimensions](riesz-rearrangement.md)
- [Pólya–Szegő inequality for the kinetic energy](polya-szego-kinetic-energy.md)
- [Compactness of the radial Sobolev embedding on $\mathbb R^3$](radial-sobolev-compactness.md)
- [Attainment of the Choquard infimum](choquard-attainment.md)
- [Euler–Lagrange equation for a Choquard minimizer](choquard-euler-lagrange.md)
- [Lieb's uniqueness theorem for the Choquard ground state](choquard-uniqueness.md)
- [Mass scaling of the Choquard ground state](choquard-profile-scaling.md)

The [whole-space Sobolev inequality](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-inequality-rn.md)
with $n=3$ and $p=2$ supplies the $L^6$ bound. Rearrangement favours both
terms: the interaction enters with a minus sign, so increasing it lowers the
energy, as does decreasing the kinetic term. Radial compactness applies at
$12/5$, the exponent for which the density belongs to $L^{6/5}$.

The mass parameter $N$ is squared norm, not particle mass. In the convention
with $2m=1$ and a factor $1/2$ on the interaction, the wave function
$\sqrt{2}\,u$ has mass $2N$ and energy $2\mathcal E(u)$. With the convention
used here, varying the quartic interaction gives the factor two in the
stationary equation. Scaling the infimum does not require uniqueness;
identifying the scaled profile does.

A separate question is whether every minimizer is of the form
$e^{i\theta}\varphi_N(\cdot-a)$ with $\theta\in\mathbb R$ and $a\in\mathbb R^3$.
The rearrangement route to this classification also needs the equality cases
for the interaction and for the gradient bound on passing to the modulus.

## Sources

- For the Schrödinger–Newton model and uniqueness: V. Moroz and J. Van Schaftingen, *A guide to the Choquard equation*, Journal of Fixed Point Theory and Applications 19 (2017), §§2.1 and 3.3.5 (not read; unverified).
- For the physical proposal: R. Penrose, *On gravity's role in quantum state reduction*, General Relativity and Gravitation 28 (1996), pp. 581–600 (not read; unverified).
- For the analogous pseudorelativistic symmetry question and the normalization of the nonrelativistic problem: E. Lenzmann, *Uniqueness of ground states for pseudorelativistic Hartree equations*, Analysis & PDE 2 (2009), §1 and §3, (3.4)–(3.5) (not read; unverified).
