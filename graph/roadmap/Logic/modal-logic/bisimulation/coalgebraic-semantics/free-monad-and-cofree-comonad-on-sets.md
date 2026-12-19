# Free monad and cofree comonad of a set endofunctor

Let $\Sigma$ and $B$ be [endofunctors](../../../../CategoryTheory/categories-and-functors/functor.md) on sets. Suppose that for every set $X$ the functor $X + \Sigma(-)$ has an initial algebra, with carrier $\Sigma^* X$ and structure $[\eta_X, \psi_X] \colon X + \Sigma\Sigma^* X \to \Sigma^* X$. Then $\Sigma^*$ is a functor, $\eta \colon \mathrm{Id} \Rightarrow \Sigma^*$ and $\psi \colon \Sigma\Sigma^* \Rightarrow \Sigma^*$ are [natural transformations](../../../../CategoryTheory/categories-and-functors/natural-transformation.md), and with the multiplication $\mu \colon \Sigma^*\Sigma^* \Rightarrow \Sigma^*$ defined by initiality, $(\Sigma^*, \eta, \mu)$ is the *free monad over $\Sigma$*; write $\iota = \psi \circ \Sigma\eta \colon \Sigma \Rightarrow \Sigma^*$. Dually, suppose that for every set $X$ the functor $B(-) \times X$ has a final [coalgebra](coalgebra-of-a-set-endofunctor.md), with carrier $B^\infty X$ and structure $\langle \theta_X, \varepsilon_X \rangle \colon B^\infty X \to B B^\infty X \times X$. Then with the comultiplication $\delta \colon B^\infty \Rightarrow B^\infty B^\infty$ defined by finality, $(B^\infty, \varepsilon, \delta)$ is the *cofree comonad over $B$*; write $\pi = B\varepsilon \circ \theta \colon B^\infty \Rightarrow B$.

## Depends on

- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)
- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)

## Proof depends on

None.

## Expansion

- Prove that $\Sigma^*$, defined on functions by initiality, is a functor, that $\eta$ and $\psi$ are natural, and that the unit $\eta$ and the multiplication $\mu$ defined by initiality make $\Sigma^*$ a monad, and that $\psi = \mu \circ \iota\Sigma^*$ (stated without proof in Klin and Nachyła, 2014, arXiv:1408.1458v1, Section 2.1).
- Prove that the counit $\varepsilon$ and the comultiplication $\delta$ defined by finality make $B^\infty$ a comonad, and that $\theta = \pi B^\infty \circ \delta$ (stated without proof in Klin and Nachyła, 2014, arXiv:1408.1458v1, Section 2.2).

## Sources

- B. Klin and B. Nachyła, "Distributive laws and decidable properties of SOS specifications", EXPRESS/SOS 2014, *EPTCS* 160, 79–93, [doi:10.4204/EPTCS.160.8](https://doi.org/10.4204/EPTCS.160.8); read in arXiv:1408.1458v1, <https://arxiv.org/abs/1408.1458v1>: Section 2.1 and Section 2.2, with Examples 1, 2 and 3.
- arXiv:1408.1458v1 (2014), read; published as B. Klin and B. Nachyła, *Distributive laws and decidable properties of SOS specifications*, EXPRESS/SOS 2014, EPTCS 160 (2014), 79–93. The step locators follow the arXiv version.
