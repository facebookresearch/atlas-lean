# The comb simulation of the plane on the lamplighter group

Use the notions of [simulations of labelled graphs](simulations-of-labelled-graphs.md). Let $L = \mathbb Z/2 \wr \mathbb Z = \langle a, b \mid (a^n b^{-n})^2 \text{ for all } n \ge 1\rangle$ be the [lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md), and let $\mathcal L$ be its Cayley graph for $S = \{a^{\pm1}, b^{\pm1}\}$, taken without reversal, each edge labelled by its generator. Here $L$ is the semidirect product $\left(\bigoplus_{i \in \mathbb Z} \mathbb Z/2\right) \rtimes \mathbb Z$ of the linked page, with $a = (0, 1)$ and $b = (\delta_0, 1)$, where $\delta_0$ is $1$ at $0$ and $0$ elsewhere (the source's $b = da$ with $d = (\delta_0, 0)$, Section 4).

**The comb.** Let $T = \{\mathtt a, \mathtt b, \mathtt s, \mathtt d, \mathtt r, \mathtt t\}$ be a set of six tiles (named after the source's labels), and let $E_a, E_b \subseteq T \times T$ be the sets of allowed pairs

$$E_a = \{(\mathtt a,\mathtt a), (\mathtt r,\mathtt r), (\mathtt r,\mathtt d), (\mathtt d,\mathtt b), (\mathtt d,\mathtt s), (\mathtt s,\mathtt s), (\mathtt s,\mathtt b), (\mathtt b,\mathtt t), (\mathtt t,\mathtt t)\},$$

$$E_b = \{(\mathtt d,\mathtt a), (\mathtt a,\mathtt b), (\mathtt t,\mathtt r), (\mathtt r,\mathtt t), (\mathtt r,\mathtt s), (\mathtt s,\mathtt r), (\mathtt s,\mathtt t), (\mathtt t,\mathtt s), (\mathtt b,\mathtt b), (\mathtt d,\mathtt d), (\mathtt r,\mathtt r), (\mathtt s,\mathtt s), (\mathtt t,\mathtt t)\}.$$

The *comb* subshift of finite type $\Omega_c$ is the set of maps $\eta : L \to T$ with $(\eta_g, \eta_{ga}) \in E_a$ and $(\eta_g, \eta_{gb}) \in E_b$ for all $g \in L$. For $\eta \in \Omega_c$, write $\mathcal L_\eta$ for $\mathcal L$ with each vertex $g$ also labelled by $\eta_g$ (each edge then labelled by its generator and the tiles at its endpoints). The *plane* is the Cayley graph of $\mathbb Z^2$ for the generators $(\pm1, 0), (0, \pm1)$, taken without reversal, with edges labelled $\rightarrow, \leftarrow, \uparrow, \downarrow$ and no vertex labels. Let $Z = \{a^n b^m a^k : n, m, k \in \mathbb Z\} \subseteq L$, and let $\eta^\circ : L \to T$ be given by $\eta^\circ_{a^n} = \mathtt a$, $\eta^\circ_{a^n b^m} = \mathtt b$, $\eta^\circ_{a^n b^{-m}} = \mathtt d$, $\eta^\circ_{a^n b^{-m} a^{-k}} = \mathtt r$ and $\eta^\circ_{a^n b^m a^k} = \mathtt t$ for $n \in \mathbb Z$ and $k, m \ge 1$, $\eta^\circ_{a^n b^m a^{-k}} = \mathtt s$ for $n \in \mathbb Z$ and $1 \le k < m$, and $\eta^\circ_g = \mathtt t$ for $g \notin Z$. Every element of $Z$ has exactly one of the forms listed (for instance $a^n b^m a^{-m} = a^{n+m} b^{-m}$ and $a^n b^{-m} a^k = a^{n-m} b^m a^{k-m}$), so $\eta^\circ$ is well defined.

**Proposition (Bartholdi and Salo).** The map $\eta^\circ$ belongs to $\Omega_c$ and $\eta^\circ_1 = \mathtt a$. There is a single finite simulator $\mathcal S$ such that, for every $\eta \in \Omega_c$ with $\eta_1 = \mathtt a$, the simulated graph $\mathcal L_\eta \rtimes \mathcal S$ contains a subgraph isomorphic to the plane as a labelled graph, and $\mathcal L_{\eta^\circ} \rtimes \mathcal S$ is isomorphic to the plane as a labelled graph.

The source takes both Cayley graphs with their reversal, and its simulator is unoriented. The form stated here, for the graphs taken without reversal, follows by pulling the source's simulator back along the map from the path subdivision of the plane's labelling graph without reversal to the one with reversal, which merges the vertices for opposite edges.

## Depends on

- [Simulations of labelled graphs](simulations-of-labelled-graphs.md)
- [Lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md)

## Proof sketch

In a configuration with $\eta_1 = \mathtt a$ the coset $\langle a \rangle$ carries $\mathtt a$ (the spine of the comb), rays in the directions $b$ and $b^{-1}$ from the spine carry $\mathtt b$ and $\mathtt d$ (the teeth and antiteeth), and the signals $\mathtt s$, $\mathtt r$, $\mathtt t$ synchronize them; on $Z$ the configuration is forced to agree with $\eta^\circ$ (Lemma 5.1). The proof of Proposition 5.2 then exhibits the simulator explicitly: each of the four steps of the plane is a finite-state walk in $\mathcal L$ that reads the tiles of the comb.

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Section 4 (the lamplighter group and its generators $a$ and $b = da$); Section 5, the tile set $\Pi_c$ and its graph $\mathcal F$, the set $Z$ defined before Lemma 5.1, Lemma 5.1 and Proposition 5.2.
