# The domino problems of quasi-isometric finitely presented blueprints with nonempty model spaces are many-one equivalent

For two finitely presented strongly connected blueprints that are quasi-isometric and both have nonempty model spaces, the domino problem of each many-one reduces to that of the other; in particular one is decidable exactly when the other is.

**Theorem (Barbieri and Bitar).** Let $\Gamma_1$ and $\Gamma_2$ be finitely presented, strongly connected blueprints that are [quasi-isometric](quasi-isometric-blueprints.md). Assume that both model spaces are nonempty. Then the $\Gamma_1$-domino problem and the $\Gamma_2$-domino problem ([domino problems of a blueprint](subshifts-and-the-domino-problem-on-a-blueprint.md)) are many-one equivalent: for each of them there is a total computable map from its inputs, an alphabet with a finite set of nearest-neighbor forbidden patterns, to the inputs of the other that preserves the answer (Theorem 5.3 of the source). In particular, the $\Gamma_1$-domino problem is decidable if and only if the $\Gamma_2$-domino problem is (Theorem A of the source).

## Depends on

- [Subshifts of finite type on a blueprint and its domino problem](subshifts-and-the-domino-problem-on-a-blueprint.md)
- [Strongly connected and quasi-isometric blueprints](quasi-isometric-blueprints.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The source derives the theorem from its encoding theorem for quasi-isometries (Theorem 4.7). For finitely presented strongly connected blueprints $\Gamma_1$ and $\Gamma_2$, a positive integer $N$ and a set $\mathcal{F}$ of forbidden patterns for $\Gamma_2$, it gives a set $\mathcal{F}'(\mathcal{F}, N)$ of forbidden patterns for $\Gamma_1$, effectively constructed from $N$ and $\mathcal{F}$ and finite when $\mathcal{F}$ is, whose $\Gamma_1$-subshift $\mathtt{QI}(\mathcal{F}, N)$ encodes configurations of $X[\Gamma_2, \mathcal{F}]$ through at most $N$-to-one quasi-isometries from model graphs of $\Gamma_2$ to model graphs of $\Gamma_1$; its letters record, for up to $N$ preimages of a vertex, a state, a color and where each generator of $\Gamma_2$ leads in $\Gamma_1$, and its forbidden patterns check that this coding is consistent with the relations of $\Gamma_2$ (conditions C0 to C5 of Section 4.2). When the blueprints are quasi-isometric and both model spaces are nonempty, there is one $N$ such that $\mathtt{QI}(\mathcal{F}, N) \ne \varnothing$ exactly when $X[\Gamma_2, \mathcal{F}] \ne \varnothing$, for every $\mathcal{F}$; this reduces the $\Gamma_2$-domino problem to the $\Gamma_1$-domino problem, and symmetry gives the other reduction. A complete expansion states Theorem 4.7, with the coding of Definition 4.6, as its own page and links it. A complete expansion also adds a page for Proposition 3.12 in this form: on a finitely generated blueprint on which every state is the initial state of some generator, every SFT is conjugate to a nearest-neighbor SFT, whose letters record the configuration on all words up to a fixed length.

The source states Proposition 3.12 for every SFT. It fails when some state is the initial state of no generator. A model with such a state at $\varepsilon$ has support $\{\varepsilon\}$, so no forbidden pattern with support $\{\varepsilon, s\}$ restricts its colorings. For example, take three states $a$, $b$, $c$ and one generator $s$ with $\mathfrak{i}(s) = c$ and $\mathfrak{t}(s) = \{c\}$, and the relation $(s, \varepsilon)$. There are three models, one for each state at $\varepsilon$, and each has a model graph with one vertex. Over one color, forbidding the pattern with support $\{\varepsilon\}$ at the state $b$ and the one at the state $c$ leaves exactly one configuration. A nearest-neighbor SFT over $n$ colors contains all $n$ colorings of the model at $a$ and all $n$ of the model at $b$, so it never has exactly one configuration.

For the theorem, blueprints with such a state are a separate and elementary case. The one-vertex model graph makes every model graph of both blueprints quasi-isometric to a point, hence bounded, and finite because there are finitely many generators. By compactness there are then only finitely many models, and both domino problems are decidable. Each of them has inputs with the answer yes and, with the empty alphabet, inputs with the answer no, so each many-one reduces to the other.

## Sources

- S. Barbieri and N. Bitar, "A general framework for quasi-isometries in symbolic dynamics beyond groups", *Journal of Modern Dynamics* 22:417–467, 2026, doi:10.3934/jmd.2026011; read in arXiv:2504.05194v2, with the numbering of that version: Theorem A of the introduction, Theorem 5.3 of Section 5.1 with its proof, Theorem 4.7 and Definition 4.6 of Section 4.2, and Proposition 3.12; many-one reductions as defined in Section 3.1.
