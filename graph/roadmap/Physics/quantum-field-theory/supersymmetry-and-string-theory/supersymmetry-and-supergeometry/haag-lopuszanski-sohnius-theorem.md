# Haag–Łopuszański–Sohnius theorem

Under the Coleman–Mandula hypotheses, if the symmetries of the $S$-matrix may also include fermionic generators forming a Lie superalgebra, then the odd generators are $\mathcal{N}$ pairs of Weyl spinors whose anticommutators are translations and antisymmetric central charges: the symmetry algebra is an extended super-Poincaré algebra.

**Setting.** Keep hypotheses 1–3 of the [Coleman–Mandula theorem](coleman-mandula-theorem.md): only massive particles, finitely many below each mass, nontrivial two-body scattering and analytic elastic amplitudes in four-dimensional Minkowski space. Replace the symmetry group by a real $\mathbb{Z}_2$-graded Lie superalgebra $\mathfrak{g}=\mathfrak{g}_{\bar0}\oplus\mathfrak{g}_{\bar1}$ of operators commuting with $S$, with finite-dimensional odd part: the even generators are as in hypothesis 4 there, the odd generators change the fermion number by an odd amount, carry one-particle states to one-particle states, and act on multiparticle states as graded derivations of the graded tensor product, and the bracket of two odd generators is their anticommutator.

**Theorem.** Under these hypotheses the even part is $\mathfrak{g}_{\bar0}=\mathfrak{p}\oplus\mathfrak{i}$ as in the Coleman–Mandula theorem, and there are an integer $\mathcal{N}\ge0$ and a basis of the complexified odd part consisting of $Q^I_\alpha$ and $\bar Q_{I\dot\beta}=(Q^I_\beta)^\dagger$, for $I=1,\dots,\mathcal{N}$, $\alpha\in\{1,2\}$, $\dot\beta\in\{\dot1,\dot2\}$, such that:

1. $[P_\mu,Q^I_\alpha]=[P_\mu,\bar Q_{I\dot\beta}]=0$, and each $Q^I$ transforms as a left-handed and each $\bar Q_I$ as a right-handed Weyl spinor under the Lorentz algebra;
2. in the conventions of the [super-Poincaré algebra](super-poincare-lie-superalgebra.md),

    $$
    \{Q^I_\alpha,\bar Q_{J\dot\beta}\}=2\,\delta^I_J\,\sigma^\mu_{\alpha\dot\beta}P_\mu,\qquad
    \{Q^I_\alpha,Q^J_\beta\}=\varepsilon_{\alpha\beta}Z^{IJ},\qquad
    \{\bar Q_{I\dot\alpha},\bar Q_{J\dot\beta}\}=\varepsilon_{\dot\alpha\dot\beta}\bar Z_{IJ},
    $$

    where $\varepsilon$ is antisymmetric with $\varepsilon_{12}=\varepsilon_{\dot1\dot2}=1$, the central charges satisfy $Z^{IJ}=-Z^{JI}$ and $\bar Z_{IJ}=(Z^{IJ})^\dagger$, and they lie in the internal algebra $\mathfrak{i}$ and commute with every element of $\mathfrak{g}$;
3. the internal algebra acts on the odd generators only through their index $I$: for $T\in\mathfrak{i}$, $[T,Q^I_\alpha]=-\sum_J t(T)^I{}_J\,Q^J_\alpha$ for an $\mathcal{N}\times\mathcal{N}$ matrix representation $t$.

For $\mathcal{N}=1$ the central charges vanish and $\mathfrak{g}$ is the $\mathcal{N}=1$ super-Poincaré algebra plus internal symmetries. For $\mathcal{N}=0$ the statement reduces to the Coleman–Mandula theorem. The theorem classifies the possible symmetry superalgebras of such an $S$-matrix; it does not assert that any is realized in nature.

## Depends on

- [Coleman–Mandula theorem](coleman-mandula-theorem.md)
- [Four-dimensional N = 1 super-Poincaré Lie superalgebra](super-poincare-lie-superalgebra.md)
- [Four-dimensional N-extended super-Poincaré Lie superalgebra with central charges](extended-super-poincare-lie-superalgebra.md)

## Proof depends on

- [Coleman–Mandula theorem](coleman-mandula-theorem.md)
- [Four-dimensional N = 1 super-Poincaré Lie superalgebra](super-poincare-lie-superalgebra.md)

## Expansion

The node needs, beyond the prerequisites listed on the Coleman–Mandula page: the definition of a real Lie superalgebra and of its unitary representations by graded operators; graded tensor products of one-particle states with fermion statistics, and the graded action of odd symmetry generators on them; and the finite-dimensional representation theory of $\mathfrak{sl}(2,\mathbb{C})$ used to show that the odd generators transform in $(\tfrac12,0)\oplus(0,\tfrac12)$. The $\mathcal{N}$-extended super-Poincaré algebra with central charges has [its own definition page](extended-super-poincare-lie-superalgebra.md). A good expansion splits the proof into: the odd generators commute with translations and are Weyl spinors; the anticommutator of $Q$ and $\bar Q$ is proportional to $\sigma^\mu P_\mu$ with a positive-definite coefficient matrix that can be normalized to $\delta^I_J$; and the anticommutator of two $Q$'s is central.

## Sources

- A. Bilal, "Introduction to Supersymmetry", LPTENS-01/04 lecture notes ([arXiv:hep-th/0101055v1](https://arxiv.org/abs/hep-th/0101055v1)), §3.1, equations (3.1)–(3.3) (extended $\mathcal{N}$-supersymmetry algebra and antisymmetric central charges $Z^{IJ}=-Z^{JI}$).
- S. Weinberg, *The Quantum Theory of Fields, Vol. III: Supersymmetry*, Cambridge University Press, 2000, Chapter 25 (not read; unverified).
- J. Wess and J. Bagger, *Supersymmetry and Supergravity*, 2nd edition, Princeton University Press, 1992, Chapters I–II (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §§31.2–31.3 (not read; unverified).
