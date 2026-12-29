# Breuillard–Green–Tao uniform expansion for finite Suzuki groups

There exist absolute constants $k \in \mathbb{N}$ and $\varepsilon > 0$ such that every finite Suzuki simple group $\mathrm{Sz}(2^{2m+1})$ ($m \ge 1$) admits a symmetric generating set of size at most $k$ with Kazhdan constant at least $\varepsilon$.

There exist universal constants $k \in \mathbb{N}$ and $\varepsilon > 0$ such that for every integer $m \ge 1$, the finite Suzuki simple group $\mathrm{Sz}(2^{2m+1}) = {}^2 B_2(2^{2m+1})$ admits a symmetric generating set $S \subseteq \mathrm{Sz}(2^{2m+1}) \setminus \{1\}$ of cardinality $|S| \le k$ whose Kazhdan constant satisfies

$$\kappa\bigl(\mathrm{Sz}(2^{2m+1}), S\bigr) \ge \varepsilon.$$

## Depends on

- [Kazhdan constant of a finite group with respect to a subset](kazhdan-constant-of-a-finite-group.md)

## Proof depends on

- [Kazhdan constant of a finite group with respect to a subset](kazhdan-constant-of-a-finite-group.md)
- [Two-sided equivalence between Kazhdan constant and Cayley spectral gap](kazhdan-constant-spectral-gap-equivalence.md)
- [Non-commutative Balog–Szemerédi–Gowers theorem](../../../GraphTheory/algebraic-graph-theory/bourgain-gamburd-spectral-expansion/non-commutative-balog-szemeredi-gowers.md)

## Expansion

Decompose the Breuillard–Green–Tao proof into: (1) constructing generating pairs in $\mathrm{Sz}(q)$ ($q = 2^{2m+1}$) with controlled escape from proper subgroups, (2) establishing the product theorem for approximate subgroups inside $\mathrm{Sz}(q)$ via escape from subvarieties and Larsen–Pink dimensional bounds, and (3) applying the Bourgain–Gamburd $\ell^2$-flattening machine via non-commutative Balog–Szemerédi–Gowers and the minimal representation degree bound for $\mathrm{Sz}(q)$ to deduce a uniform spectral gap and Kazhdan constant.

- Define, for $q = 2^{2m+1}$ ($m \ge 1$) and the field automorphism $\theta \colon x \mapsto x^{2^{m+1}}$ of $\mathbb{F}_q$ (so that $(x^\theta)^\theta = x^2$), the $4 \times 4$ matrices over $\mathbb{F}_q$ $u(a,b,\alpha,\beta) = \begin{pmatrix} 1 & 0 & 0 & 0 \\ \alpha & 1 & 0 & 0 \\ \alpha a + \beta & a & 1 & 0 \\ \alpha^2 a + \alpha\beta + b & \beta & \alpha & 1 \end{pmatrix}$, $d(c,\gamma) = \mathrm{diag}(c\gamma, \gamma, \gamma^{-1}, \gamma^{-1} c^{-1})$, and $T = \begin{pmatrix} 0 & 0 & 0 & 1 \\ 0 & 0 & 1 & 0 \\ 0 & 1 & 0 & 0 \\ 1 & 0 & 0 & 0 \end{pmatrix}$, the matrices $U(\alpha,\beta) = u(\alpha^\theta, \beta^\theta, \alpha, \beta)$ and $D(\gamma) = d(\gamma^\theta, \gamma)$, the set $\mathrm{Sz}(q) = \{U(\alpha,\beta) D(\gamma) T U(\alpha',\beta') : \alpha,\alpha',\beta,\beta' \in \mathbb{F}_q,\ \gamma \in \mathbb{F}_q^\times\} \cup \{U(\alpha,\beta) D(\gamma) : \alpha,\beta \in \mathbb{F}_q,\ \gamma \in \mathbb{F}_q^\times\}$, and $B = \{U(\alpha,\beta) D(\gamma) : \alpha,\beta \in \mathbb{F}_q,\ \gamma \in \mathbb{F}_q^\times\}$ (Breuillard, Green and Tao, 2011, Section 3, Definition 3.1, p. 285).
- Prove that $\mathrm{Sz}(q)$ is a subgroup of $\mathrm{Sp}_4(\mathbb{F}_q) = \{A \in \mathrm{SL}_4(\mathbb{F}_q) : A^{t} T A = T\}$ and $B$ is a subgroup of $\mathrm{Sz}(q)$ (stated without proof in Breuillard, Green and Tao, 2011, Section 3, p. 285).
- Prove that the parametrisations in the definition of $\mathrm{Sz}(q)$ and $B$ are unique, so that $|B| = q^2(q-1)$ and $|\mathrm{Sz}(q)| = q^2(q^2+1)(q-1)$ (stated without proof in Breuillard, Green and Tao, 2011, Section 3, p. 285).
- Prove the product theorem for $\mathrm{Sz}(q)$: if $A \subseteq \mathrm{Sz}(q)$ is a $K$-approximate subgroup generating $\mathrm{Sz}(q)$, then either $|A| \le K^{O(1)}$ or $|\mathrm{Sz}(q)|/|A| \le K^{O(1)}$ (used without proof in Breuillard, Green and Tao, 2011, Section 2, Theorem 2.1, p. 283, citing Pyber and Szabó, 2010, Growth in finite simple groups of Lie type of bounded rank).
- Prove the quasirandomness bound for $\mathrm{Sz}(q)$: the smallest dimension of a nontrivial complex irreducible representation of $\mathrm{Sz}(q)$ is at least $c q^{3/2}$ for an absolute constant $c > 0$ (used without proof in Breuillard, Green and Tao, 2011, Section 2, Theorem 2.2, p. 283, citing Landazuri and Seitz, 1974, On the minimal degrees of projective representations of the finite Chevalley groups).
- Prove the subgroup classification for $\mathrm{Sz}(q)$: every proper subgroup $H < \mathrm{Sz}(q)$ is either a conjugate of $\mathrm{Sz}(q_0)$ for a proper subfield $\mathbb{F}_{q_0} \subsetneq \mathbb{F}_q$ or a $3$-step solvable group (used without proof in Breuillard, Green and Tao, 2011, Section 3, Lemma 3.2, pp. 285–286, citing Wilson, 2009, The finite simple groups).
- Prove that there exists an absolute constant $c > 0$ such that every polynomial $f$ in $16$ variables over $\overline{\mathbb{F}}_2$ of degree at most $c q^{1/2}$ that vanishes identically on $\mathrm{Sz}(q) \setminus B$ vanishes identically on $\mathrm{Sp}_4(\overline{\mathbb{F}}_2)$ (stated without proof in Breuillard, Green and Tao, 2011, Appendix A, Lemma A.1, pp. 293–294).
- Prove that every nontrivial reduced word $w \in F_2$ satisfying $w(a, b) = \mathrm{id}$ for all $a, b \in \mathrm{Sz}(q) \setminus B$ has length at least $c q^{1/2}$ for an absolute constant $c > 0$ (stated without proof in Breuillard, Green and Tao, 2011, Section 3, Lemma 3.4, p. 286, and Appendix A, pp. 294–295).
- Prove that for every integer $L \ge 1$, every subset $S$ of the ball $W_k(L)$ of words of length at most $L$ in the free group $F_k$ such that the $\ell$-fold iterated commutator (with $[x, y] = x^{-1} y^{-1} x y$) of every $2^\ell$-tuple of elements of $S$ is the identity satisfies $|S| \ll_\ell L^{2\ell}$ (not covered in Breuillard, Green and Tao, 2011, Section 4, Lemma 4.1, pp. 287–288, which omits the hypothesis $L \ge 1$; $L \ge 1$ is added here).
- Prove the twisted Schwartz–Zippel bound: if $P \colon \mathbb{F}_q^k \times \mathbb{F}_q^k \to \mathbb{F}_q$ ($q = 2^{2m+1}$, $\theta = 2^{m+1}$) has degree at most $d$ in each variable and $P(x_1, \dots, x_k, x_1^\theta, \dots, x_k^\theta)$ does not vanish identically on $\mathbb{F}_q^k$, then $\mathbb{P}_{x \in \mathbb{F}_q^k}[P(x_1, \dots, x_k, x_1^\theta, \dots, x_k^\theta) = 0] = O(k d q^{-1/2})$ (Breuillard, Green and Tao, 2011, Section 4, Lemma 4.2, p. 290).
- Prove the large-girth bound for $\mathrm{Sz}(q)$: there exists an absolute constant $\kappa > 0$ such that with probability $1 - o_{q \to \infty}(1)$, a uniformly random pair $(a, b) \in \mathrm{Sz}(q)^2$ satisfies $w(a, b) \ne \mathrm{id}$ for every nontrivial reduced word $w \in F_2$ of length at most $\kappa \log q$ (Breuillard, Green and Tao, 2011, Section 3, Lemma 3.5, pp. 286–287, and Appendix B, pp. 295–296).
- Prove the non-concentration estimate for $\mathrm{Sz}(q)$: there exist absolute constants $C, \delta > 0$ such that for a $1 - o_{q \to \infty}(1)$ proportion of pairs $(a, b) \in \mathrm{Sz}(q)^2$, the $n$-fold convolution of the probability measure $\mu_{a,b}$ assigning weight $1/4$ to each of $a, a^{-1}, b, b^{-1}$ satisfies $\sup_{H < \mathrm{Sz}(q)} \mu_{a,b}^{(n)}(H) < q^{-\delta}$ over all proper subgroups $H$ of $\mathrm{Sz}(q)$ for all $n > C \log q$ (stated without proof in Breuillard, Green and Tao, 2011, Section 2, Theorem 2.3, p. 284, and Section 4, pp. 287–292).

## Sources

- E. Breuillard, B. Green, and T. Tao, *Suzuki groups as expanders*, Groups Geom. Dyn. 5(2) (2011), 281–299, Theorem 1.1, [DOI: 10.4171/ggd/128](https://doi.org/10.4171/ggd/128).
