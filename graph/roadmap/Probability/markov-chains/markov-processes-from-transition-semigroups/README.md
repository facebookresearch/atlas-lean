# Markov processes from transition semigroups

- [Finite-dimensional kernel of a Markov semigroup at ordered times](finite-chain-kernel.md)
- [Finite-dimensional law of a Markov semigroup from a starting point](finite-chain-law.md)
- [Composition rule for finite-chain kernels](finite-chain-kernel-comp.md)
- [Removing one coordinate from a finite vector](erase-coordinate.md)
- [Deleting the first time from a finite Markov chain kernel](finite-chain-kernel-map-erase-coordinate.md)
- [Deleting one time from a finite Markov chain kernel](finite-chain-kernel-map-erase-coordinate-2.md)
- [Restricting a finite Markov kernel along an increasing reindexing](finite-chain-kernel-map-strict-mono.md)
- [Restricting a finite Markov law along an increasing reindexing](finite-chain-law-map-strict-mono.md)
- [Appending one time to a finite chain law](map-init-last-finite-chain-law-snoc.md)
- [Reindexing an ordered vector by a finite set](order-measurable-equiv.md)
- [Increasing reindexing of a subset within a finite set](order-restriction.md)
- [Markov law at a finite set of times](finite-law.md)
- [Finite Markov laws form a projective family](is-projective-measure-family-finite-law.md)
- [Kolmogorov extension for Markov semigroup laws](exists-projective-limit.md)
- [Path-space measure of a Markov semigroup](path-measure.md)
- [Path measure is the projective limit of the finite Markov laws](is-projective-limit-path-measure.md)
- [Finite projections of the Markov path measure](map-restrict-path-measure.md)
- [Ordered finite projections of the Markov path measure](map-ordered-path-measure.md)
- [Markov path measure with a prescribed initial law](path-measure-with-an-initial-law.md)
- [Representation of positive unital operators by Markov kernels](exists-markov-kernel-of-positive-linear.md)
- [Positive operators on $C(E)$ are given by Markov kernels](exists-markov-kernel-of-positive-operato.md)
- [Markov kernel of a positive unital operator](markov-kernel-of-positive-operator.md)
- [Kernel of a positive operator represents it on continuous functions](integral-markov-kernel-of-positive-opera.md)
- [Markov kernels are determined by integrals of continuous functions](kernel-ext-of-forall-integral-continuous.md)
- [Identity operator gives the identity kernel](markov-kernel-of-positive-operator-id.md)
- [Identity operator kernel is pointwise Dirac](markov-kernel-of-positive-operator-id-ap.md)
- [Operator composition corresponds to kernel composition](markov-kernel-of-positive-operator-comp.md)
- [Uniform small-time kernel tails on a compact state space](uniform-small-time-tail.md)

## Related topics

- [Dirichlet forms](../dirichlet-forms/README.md): Fukushima's and Albeverio–Ma–Röckner's constructions of Markov processes with regular paths from Dirichlet forms.

- [Bounded-rate jump Markov process on a compact space by uniformization](bounded-rate-jump-markov-process-on-a-compact-sp.md)
- [Discounted resolvents of a Feller process are supermartingales](discounted-resolvent-supermartingale.md)
- [One-sided limits on rational times for a compact Feller process](one-sided-limits-on-rational-times-for-a-feller-process.md)
- [Càdlàg paths from left limits along rational times](cadlag-from-left-rational-limits.md)
- [Càdlàg path law of a compact Feller semigroup](cadlag-path-law-of-a-compact-feller-semigroup.md)
- [Markov identity at the next dyadic time](markov-identity-at-the-next-dyadic-time.md)
- [Strong Markov identity for a compact Feller process](compact-feller-strong-markov-identity.md)
- [Finite-dimensional laws after stopping a compact Feller process](compact-feller-laws-after-stopping.md)
- [Continuous realization of a Markov family via a moment bound](continuous-realization-of-a-feller-family-via-a.md)
- [Strong convergence of the scaled resolvent and Yosida approximations](strong-convergence-of-yosida-approximations.md)
- [Contractive semigroups of the Yosida approximations](contractive-semigroup-limit-of-yosida-approximations.md)
- [Hille–Yosida generation of a contraction semigroup](hille-yosida-contraction-generation.md)
- [Closedness and dense domain of a contraction semigroup generator](closedness-and-density-of-contraction-generators.md)
- [Laplace resolvent of a contraction semigroup](laplace-resolvent-of-contraction-semigroups.md)
- [Semigroup convergence implies finite-dimensional convergence](semigroup-convergence-implies-finite-dimensional.md)
- [Trotter-Kurtz: chain semigroups converge to a limit semigroup](trotter-kurtz-chain-semigroups-converge-to-a-lim.md)
- [Centered Neumann difference operator on an interval](neumann-generator-of-a-reflected-walk.md)
- [Contact process](contact-process/README.md)

## Two tests for the moment bound

The continuous realization criterion requires a displacement moment bounded by $Ct^{1+a}$,
uniformly in the starting state, with $a>0$.

**Reflected Brownian motion.** For $x\in[0,1]$, fold $x+B_t$ back into the interval by
$\varphi(z)=\operatorname{dist}(z,2\mathbb Z)$, where $B$ is standard Brownian motion. The resulting
laws $K_t(x,\cdot)$ compose: every $z$ is of the form $2k\pm\varphi(z)$ for an integer $k$, so by
periodicity, evenness and symmetry of an independent Brownian increment, folding before the increment
does not change the law after the final fold. Distance to a set is $1$-Lipschitz and $\varphi(x)=x$.
Thus the [Gaussian fourth moment](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/integral-pow-four-gaussian-real.md)
gives $\int |x-y|^4 K_t(x,dy)\le \mathbb E|B_t|^4=3t^2$, uniformly even at the endpoints.

**A jump between two states.** To test the estimate itself, take distinct real states $u,v$ with rates
$\lambda>0$ from $u$ to $v$ and $\mu\ge 0$ back. By the [two-state transition formula](../finite-continuous-time-markov-chains/the-sticky-equal-input-kernel-on-a-finite-state/ctmc-transition-two-state-rate.md),
for every $p>0$,

$$
\mathbb E_u |X_t-X_0|^p
= |u-v|^p\frac{\lambda}{\lambda+\mu}(1-e^{-(\lambda+\mu)t})
\sim |u-v|^p\lambda t\qquad(t\downarrow 0).
$$

No power $t^{1+a}$ with $a>0$ can bound this up to a constant. The positive exit rate matters:
from an absorbing state the displacement is zero.
