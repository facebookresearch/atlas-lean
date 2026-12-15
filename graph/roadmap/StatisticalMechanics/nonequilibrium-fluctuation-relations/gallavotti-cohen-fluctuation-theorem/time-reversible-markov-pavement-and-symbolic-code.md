# A time-reversible Markov pavement and its symbolic code

Cutting phase space into rectangles whose stable and unstable boundaries are carried into themselves codes the dynamics as a shift, and the cut can be chosen to commute with time reversal.

**Lemma.** Let $(M, \Phi, i)$ be a [time-reversible dissipative transitive Anosov system](time-reversible-anosov-nonequilibrium-steady-state.md).

A *rectangle* with centre $x$ and axes $\Delta^u \subseteq W^u_x$, $\Delta^s \subseteq W^s_x$ is the set of the points $\xi \times \eta = W^{s,\delta}_\xi \cap W^{u,\delta}_\eta$ for $\xi \in \Delta^u$ and $\eta \in \Delta^s$, where $\delta$ is smaller than the smallest curvature radius of the stable and unstable manifolds, the axes are connected surface elements containing $x$ whose boundaries have zero surface area in $W^u_x$ and $W^s_x$, and each such intersection is a single point. Its *unstable boundary* is $\partial_u E = \Delta^u \times \partial\Delta^s$ and its *stable boundary* is $\partial_s E = \partial\Delta^u \times \Delta^s$. A *pavement* $\mathcal E = (E_1, \ldots, E_N)$ is a cover of $M$ by rectangles with pairwise disjoint interiors, and it is *Markovian* if

$$
\Phi\,\partial_s \mathcal E \subseteq \partial_s \mathcal E , \qquad \Phi^{-1} \partial_u \mathcal E \subseteq \partial_u \mathcal E .
$$

Then:

1. (Sinai.) A Markovian pavement exists. Setting $M_{jj'} = 0$ when $\Phi E_j^0 \cap E_{j'}^0 = \emptyset$ and $1$ otherwise, the space $\mathcal C$ of sequences $j = (j_k)_{k \in \mathbb Z}$ with $M_{j_k j_{k+1}} = 1$ is a subshift of finite type whose transition matrix is transitive, since $(M, \Phi)$ is.
2. For $\delta$ small enough the *symbolic code* $X(j) = \bigcap_{k \in \mathbb Z} \Phi^{-k} E_{j_k}$ is continuous and bijective between the complement in $\mathcal C$ of the preimage of $\mathcal N = \bigcup_{k \in \mathbb Z} \Phi^k \partial\mathcal E$ and the complement of $\mathcal N$ in $M$, and it carries the left shift $\vartheta$ to $\Phi$: $\Phi X(j) = X(\vartheta j)$.
3. The intersection $\mathcal E \vee \mathcal E'$ of two Markovian pavements is Markovian, and $i\mathcal E$ is Markovian whenever $\mathcal E$ is, since $i\Phi = \Phi^{-1} i$ and $iW^u_x = W^s_{ix}$. Hence $\mathcal E_0 \vee i\mathcal E_0$ is a Markovian pavement equal to its own image under $i$: a *time-reversible* Markov pavement exists, and the centres of its rectangles may be chosen so that the centre of $iE$ is the image under $i$ of the centre of $E$.

## Depends on

- [Time-reversible Anosov dynamical system and entropy production rate](time-reversible-anosov-nonequilibrium-steady-state.md)

## Proof depends on

- [Time reversal exchanges the stable and unstable Jacobians](time-reversal-exchanges-the-jacobians.md)
- [Sinai–Ruelle–Bowen theorem for Axiom A attractors](../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/sinai-ruelle-bowen-theorem-for-axiom-a-attractors.md)

## Sources

- G. Gallavotti, "Reversible Anosov diffeomorphisms and large deviations", *Mathematical Physics Electronic Journal* 1 (1995), no. 1, 12 pp., accepted 3 May 1995; numbering of arXiv:chao-dyn/9501011v1: §1, the definitions of a rectangle, a pavement and a Markovian pavement, equations (1.2) and (1.3) with the statement that the code is continuous and one-to-one off the boundaries and carries the shift to the map, and §4, Lemma 3 with its proof.
- Ya. G. Sinai, "Markov partitions and C-diffeomorphisms", *Functional Analysis and its Applications* 2 (1968), no. 1, 61–82, and "Construction of Markov partitions", *Functional Analysis and its Applications* 2 (1968), no. 3, 245–253: the existence of a Markov partition of a transitive Anosov diffeomorphism, which the above cites for part 1.
- R. Bowen, [*Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*](https://doi.org/10.1007/BFb0081284), Lecture Notes in Mathematics 470, Springer, 1975, Chapter 3 (Markov partitions of a basic set and the coding they give).
