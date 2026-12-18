# PHP switching lemma and k-evaluations for bounded-depth Frege

Pitassi, Beame, and Impagliazzo's pigeonhole switching lemma (Lemma 5) on random partial matching restrictions $\mathcal{Q}_D^p$ yields an explicit $\exp(\Omega(n^{6^{-(d+c)}}))$ depth-$d$ refutation lower bound for $\mathrm{PHP}^{n+1}_n$ in system $H$, and Krajíček, Pudlák, and Woods independently obtain exponential bounds via $k$-evaluations, giving unprovability of $\mathrm{PHP}$ in $S_2(R)$.

Let $D = D_0 \cup D_1$ be a disjoint union with $|D_0| = n + 1$ pigeons and $|D_1| = n$ holes, over variables $\{P_{u,v} : u \in D_0,\ v \in D_1\}$, and let $0 < p < 1$. Following Pitassi, Beame, and Impagliazzo (1993, Sections 2.1–2.3 and Section 3):

- *Balanced random $1$-$1$ restrictions $\mathcal{R}_{D'}^p$ (Section 2.1):* On balanced disjoint sets $D' = D'_0 \cup D'_1$ with $|D'_0| = |D'_1| = n$, sample a triple $\langle S_0, S_1, \pi \rangle$ by choosing $K \sim \mathrm{Binomial}(n, p)$, picking uniformly random subsets $S_0 \subseteq D'_0$ and $S_1 \subseteq D'_1$ of size $K$ (equivalently including each element of $D'_0$ independently with probability $p$ and selecting $S_1 \subseteq D'_1$ of size $|S_0|$ uniformly at random), and picking a uniformly random bijection $\pi : D'_0 \setminus S_0 \to D'_1 \setminus S_1$.
- *Random pigeonhole restrictions $\mathcal{Q}_D^p$ (Section 2.2):* Sample $\rho = \langle i, S_0, S_1, \pi \rangle$ by choosing a spare pigeon $i \in D_0$ uniformly at random and drawing $\langle S_0, S_1, \pi \rangle$ from $\mathcal{R}_{(D_0 \setminus \{i\}) \cup D_1}^p$. The restriction leaves $K$ unmatched holes ($S_1$) and $K + 1$ unmatched pigeons ($S_0 \cup \{i\}$), where $K \sim \mathrm{Binomial}(n, p)$, assigning $\rho(P_{u,v}) = *$ for $u \in S_0 \cup \{i\}, v \in S_1$, $\rho(P_{u,v}) = 1$ for $u \notin S_0 \cup \{i\}, v \notin S_1, \pi(u) = v$, and $\rho(P_{u,v}) = 0$ otherwise.
- *Map disjunctions and $1$-$1$ decision trees (Sections 2.3 and 3):* A *map* over $D$ is a conjunction $\bigwedge \Gamma$ of variables whose left indices (in $D_0$) are pairwise distinct and whose right indices (in $D_1$) are pairwise distinct (a *$t$-map* if $|\Gamma| \le t$). A *map disjunction* is an $\mathrm{OR}$ of maps, and an *$r$-disjunction* is a map disjunction whose maps all have size at most $r$. A *$1$-$1$ decision tree* over $D$ is a rooted tree whose internal nodes query an unmatched element $u \in D_0$ (branching on all pairs $[u, v]$ for unused $v \in D_1$) or $v \in D_1$ (branching on all pairs $[u, v]$ for unused $u \in D_0$) and whose leaves carry labels in $\{0, 1\}$; it *represents* a Boolean function $f$ if every $1$-$1$ assignment extending a root-to-leaf path agrees with the leaf label. Write $\delta(f)$ for the minimum height of a $1$-$1$ decision tree representing $f$, taking $\delta(f) = \infty$ if no $1$-$1$ decision tree represents $f$.

**Theorem (Pitassi–Beame–Impagliazzo; Krajíček–Pudlák–Woods).**

1. *Pigeonhole Switching Lemma (Pitassi–Beame–Impagliazzo 1993, Section 3, Lemma 5, p. 107):* Let $f$ be an $r$-disjunction over $D = D_0 \cup D_1$ and draw $\rho$ at random from $\mathcal{Q}_D^p$. For all integers $s \ge 0$, $p \le 1/36$, and $p n \ge 8(s + r)^2$,

    $$
    \Pr_{\rho \sim \mathcal{Q}_D^p}\bigl[\delta(f \upharpoonright \rho) \ge s + 1\bigr] < n \alpha^s
    $$

    for every $\alpha > 0$ satisfying $(1 + 36 p^4 n^3 / \alpha^2)^r \le 2$.

2. *Explicit exponential lower bound in system $H$ (Pitassi–Beame–Impagliazzo 1993, Sections 1.1, 5.1, and 5.3, Theorem 10 and Corollary 11):* In the unbounded-fan-in refutation system $H$ over $\{\bigvee, \neg\}$ (Section 5.1: Excluded Middle, Weakening, Cut, Merging, and Unmerging; size counting occurrences of $\bigvee$ and $\neg$; depth-$d$ formulas having $d - 2$ levels of $\bigvee$ and $\neg$ above two bottom map-disjunction levels, refuting the clauses of $\neg \mathrm{PHP}_n$ to $\bigvee \emptyset$), there exists an absolute constant $c$ (chosen independently of $d$) such that for every fixed depth $d$ and all sufficiently large $n$, every depth-$d$ refutation of $\neg \mathrm{PHP}_n$ in $H$ has size at least $\exp(\Omega(n^{6^{-(d+c)}}))$ (Theorem 10), and every polynomial-size refutation in $H$ requires depth $\Omega(\log \log n)$ (Corollary 11). As noted in Section 5.1, converting a proof from another bounded-depth Frege formulation into $H$ can multiply formula depth by a constant factor, so the constants in the exponent depend on the chosen proof system and depth convention.
3. *Independent $k$-evaluation lower bound (Krajíček–Pudlák–Woods 1995, Sections 1 and 3–5):* Working with Frege proofs over $\{\bigvee, \neg\}$ where depth counts alternations of $\bigvee$ and $\neg$, Krajíček, Pudlák, and Woods independently prove via $k$-complete systems and $k$-evaluations (Section 5) that for every constant depth $d$, every depth-$d$ Frege proof of $\mathrm{PHP}_n$ has size at least $\exp(n^{\varepsilon_d})$ for a constant $\varepsilon_d > 0$.
4. *Independence from bounded arithmetic (Pitassi–Beame–Impagliazzo 1993, Section 1; Krajíček–Pudlák–Woods 1995, Introduction, author's copy p. 3):* $S_2(R) \nvdash \forall n\, \mathrm{PHP}(R, n)$ (Pitassi–Beame–Impagliazzo, Section 1), and more generally $\forall x\, \mathrm{PHP}(P, x)$ is unprovable in $I\Delta_0(P) + \{\Omega_k : k < \omega\}$, where $\Omega_k$ asserts totality of $\omega_k$ with $\omega_0(x) = x^2$, $\omega_{k+1}(x) = 2^{\omega_k(|x|)}$, and $|x| = \lceil \log_2(x + 1) \rceil$ (Krajíček–Pudlák–Woods, Introduction, author's copy p. 3, Corollary).

Whereas [Exponential lower bound for bounded-depth Frege proofs of the pigeonhole principle](../../../../../TheoryOfComputation/hierarchy-theorems-and-barriers/proof-complexity-and-barrier-frontiers/bounded-depth-frege-pigeonhole-lower-bound.md) states the qualitative $\exp(n^{\delta_d})$ separation and its high-level modular expansion, this page pins the quantitative switching lemma (Lemma 5), the explicit system-$H$ exponent $\exp(\Omega(n^{6^{-(d+c)}}))$ and depth-convention caveat, the separation between the PBI and KPW constructions, and the arithmetic independence corollaries.

## Depends on

- [Ajtai's superpolynomial lower bound for bounded-depth Frege proofs of PHP](ajtai-bounded-depth-frege-php-superpolynomial.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [Exponential lower bound for bounded-depth Frege proofs of the pigeonhole principle](../../../../../TheoryOfComputation/hierarchy-theorems-and-barriers/proof-complexity-and-barrier-frontiers/bounded-depth-frege-pigeonhole-lower-bound.md)

## Proof depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [Paris–Wilkie translation theorem for IΔ_0(R) into bounded-depth Frege](paris-wilkie-translation-theorem.md)

## Sources

- T. Pitassi, P. Beame, and R. Impagliazzo, "Exponential lower bounds for the pigeonhole principle", *Computational Complexity* 3(2):97–140, 1993, [doi:10.1007/BF01200117](https://doi.org/10.1007/BF01200117), author's copy [https://www.cs.washington.edu/homes/beame/papers/php.pdf](https://www.cs.washington.edu/homes/beame/papers/php.pdf) (Sections 2.1–2.3 and 3: $\mathcal{R}_D^p$, $\mathcal{Q}_D^p$, map disjunctions, $1$-$1$ decision trees, and Lemma 5 on p. 107; Sections 1.1, 5.1, and 5.3: system $H$, depth convention, Theorem 10, and Corollary 11; Section 1: $S_2(R)$ independence).
- J. Krajíček, P. Pudlák, and A. Woods, "An exponential lower bound to the size of bounded depth Frege proofs of the pigeonhole principle", *Random Structures and Algorithms* 7(1):15–39, 1995, [doi:10.1002/rsa.3240070103](https://doi.org/10.1002/rsa.3240070103), author's copy [https://www.karlin.mff.cuni.cz/~krajicek/php.ps](https://www.karlin.mff.cuni.cz/~krajicek/php.ps) (Introduction, author's copy p. 3: $I\Delta_0(P) + \{\Omega_k\}$ independence corollary; Section 1, author's copy p. 4: depth convention; Sections 3–5: $k$-complete systems and $k$-evaluations).
