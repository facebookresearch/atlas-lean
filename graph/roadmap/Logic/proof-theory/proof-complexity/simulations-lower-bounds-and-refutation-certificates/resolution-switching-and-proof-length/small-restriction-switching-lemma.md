# Switching lemma for small restrictions

If a random restriction satisfies every $i$-DNF of large covering number with high probability, then after the restriction every $k$-DNF has small representation height with high probability.

Take propositional variables indexed by $\mathbb{N}$; a *literal* is a pair $(x, b) \in \mathbb{N} \times \{0, 1\}$. A *term* is a finite set of literals, representing their conjunction, where the empty term $\emptyset$ stands for the constant $1$. A *DNF* is a finite set of terms, representing their disjunction, where the empty DNF $\emptyset$ stands for $0$ and $\{\emptyset\}$ stands for $1$. A DNF has *consistent terms* if no term contains both $(x, 1)$ and $(x, 0)$ for the same variable $x$; its *variables* are those occurring in its literals; and it is an *$i$-DNF* if every term has cardinality at most $i$.

A *restriction* (partial assignment) is a map $\rho \colon \mathbb{N} \to \{0, 1, \ast\}$, where $\ast$ leaves a variable unset. It *falsifies* a term $t$ if some $(x, b) \in t$ has $\rho(x) = 1 - b$, and *satisfies* $t$ if every $(x, b) \in t$ has $\rho(x) = b$. The *restriction* $F\upharpoonright_{\rho}$ of a DNF $F$ is $\{\emptyset\}$ if $\rho$ satisfies some term of $F$, and otherwise is $\{\{(x, b) \in t \mid \rho(x) = \ast\} \mid t \in F,\ \rho \text{ does not falsify } t\}$ (which is $\emptyset$ when $\rho$ falsifies every term of $F$).

A *decision tree* on $\mathbb{N}$ is a [binary decision tree](../../../../../Combinatorics/boolean-functions/osss-inequality-for-decision-trees/decision-tree.md) whose internal nodes query variables in $\mathbb{N}$ (branching on $1$ and $0$) and whose leaves are labeled $0$ or $1$; its *height* is the maximum number of queries along a root-to-leaf path (a leaf has height $0$). For $v \in \{0, 1\}$, $\mathrm{Br}_v(T)$ is the set of root-to-leaf paths of $T$ ending in a leaf labeled $v$, each viewed as the partial assignment $\pi \colon \mathbb{N} \to \{0, 1, \ast\}$ setting every queried variable on the path to the branch taken and leaving every other variable unset, with a variable queried more than once on a path keeping the answer of its query nearest the root. A decision tree $T$ *strongly represents* a DNF $F$ if every $\pi \in \mathrm{Br}_0(T)$ falsifies every term of $F$ and every $\pi \in \mathrm{Br}_1(T)$ satisfies some term of $F$. The *representation height* $h(F)$ is the minimum height of a decision tree strongly representing $F$, with the minimum of the empty set of natural numbers taken to be $0$. A finite set $S \subseteq \mathbb{N}$ is a *cover* of $F$ if every term $t \in F$ contains a literal whose variable lies in $S$, and the *covering number* $c(F)$ is the minimum cardinality of a cover of $F$, again with the minimum of the empty set of natural numbers taken to be $0$ (so a DNF containing $\emptyset$ has no cover and has $c(F) = 0$).

**Switching lemma.** Let $V \subseteq \mathbb{N}$ be a finite set of variables, let $k \ge 1$ be a natural number, and let $s, p \colon \mathbb{N} \to \mathbb{R}$ be real sequences with $s_i > 0$ for all $0 \le i < k$ and $p_i > 0$ for all $1 \le i \le k$ (only $s_0, \dots, s_{k-1}$ and $p_1, \dots, p_k$ enter the statement). Let $\mathcal{D}$ be a discrete probability distribution (probability mass function) on $\mathbb{N} \to \{0, 1, \ast\}$, and write $\Pr_{\rho \sim \mathcal{D}}[E]$ for the real value of the outer measure of $\mathcal{D}$ on an event $E$. Suppose that for every integer $i$ with $1 \le i \le k$ and every $i$-DNF $G$ with variables in $V$, consistent terms, and $c(G) > s_{i-1}$,

$$
\Pr_{\rho \sim \mathcal{D}}\bigl[G\upharpoonright_{\rho} \ne \{\emptyset\}\bigr] \le p_i .
$$

Then for every $k$-DNF $F$ with variables in $V$ and consistent terms,

$$
\Pr_{\rho \sim \mathcal{D}}\Bigl[h(F\upharpoonright_{\rho}) > \sum_{i=0}^{k-1} s_i\Bigr] \le \sum_{i=1}^{k} 2^{\sum_{j=i}^{k-1} s_j}\, p_i ,
$$

where the empty sum for $i = k$ is $0$ (so the $i = k$ summand is $p_k$) and $2^x$ denotes the real exponential.

## Remarks

The source's claims beyond the statement above.

- The source states Theorem 3.3 for all DNFs with no fixed variable set, under the convention that a set of literals containing a variable and its negation stands for the constant $0$ (Section 2, p. 3; Theorem 3.3, p. 5); the statement above restricts both the hypothesis and the conclusion to DNFs with consistent terms and variables in $V$.
- Two direct consequences stated in the source appear on sibling pages: the [normal form](switching-lemma-normal-form.md) (Corollary 3.4, p. 6) and the [uniform small-restriction form](switching-lemma-uniform-small-restrictions.md) (Corollary 3.7, p. 7).
- Unlike earlier switching lemmas, the random restriction may set only a small fraction of the $n$ variables, as few as $n^{1-\epsilon}$; in return, disjunctions of very small conjunctions become conjunctions of moderately small disjunctions, so the lemma is applied once rather than iterated, which suffices for $\mathrm{Res}(k)$ whose lines have depth two and small bottom fan-in (Section 1, p. 2).
- $\mathrm{Res}(k)$ is *strongly sound*: whenever a $k$-DNF $F$ is inferred in $\mathrm{Res}(k)$ from $F_1, \dots, F_j$ and $t_1, \dots, t_j$ are mutually consistent terms of $F_1, \dots, F_j$ respectively, some term of $F$ is implied by $\bigwedge_{i=1}^{j} t_i$ (Section 2, Lemma 2.2, p. 4).
- *Decision trees and $\mathrm{Res}(k)$ refutations*: if a set $\mathcal{C}$ of clauses of width at most $h$ has a $\mathrm{Res}(k)$ refutation in which every line $F$ satisfies $h(F) \le h$, then $\mathcal{C}$ has a resolution refutation of width at most $kh$ (Theorem 5.1, p. 10); consequently, if a partial assignment $\rho$ satisfies $h(F\upharpoonright_{\rho}) \le h$ for every line $F$ of a $\mathrm{Res}(k)$ refutation $\Gamma$ of $\mathcal{C}$, then $\mathcal{C}\upharpoonright_{\rho}$ has a resolution refutation of width at most $kh$ (Corollary 5.2, p. 11).
- *Circuit bottom fan-in separation*: for all $k \ge 1$ and $d \ge 1$, there exist $\epsilon_k, \epsilon_d > 0$ such that for every sufficiently large $m$, every depth-$(d+1)$ circuit of bottom fan-in $k$ computing the modified Sipser function $g_d^{m, k+1}$ has size at least $2^{\epsilon_k m^{\epsilon_d}}$, whereas $g_d^{m, k+1}$ is computed by a depth-$(d+1)$ circuit of bottom fan-in $k+1$ and size linear in its number of variables (Section 4.1, Definition 4.1, pp. 7-8; Section 4.2, Theorem 4.6, p. 9).

## Sources

- Nathan Segerlind, Sam Buss, and Russell Impagliazzo, [*A Switching Lemma for Small Restrictions and Lower Bounds for $k$-DNF Resolution*](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/resK/resKSIAM.pdf) (authors' copy posted on Sam Buss's web page: Section 1, p. 2; Section 2, pp. 3-4, Lemma 2.2, p. 4; Definitions 3.1 and 3.2, p. 5; Theorem 3.3, pp. 5-6; Section 4.1, Definition 4.1, pp. 7-8; Section 4.2, Theorem 4.6, p. 9; Section 5, Theorem 5.1, p. 10, and Corollary 5.2, p. 11); published in *SIAM Journal on Computing* 33(5) (2004), 1171-1200, doi:10.1137/S0097539703428555 (not read; unverified).
