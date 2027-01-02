# Regular separability can be undecidable where intersection emptiness is decidable

For two finitely presented languages $K,L\subseteq\Sigma^*$ over a common finite alphabet $\Sigma$, **intersection emptiness** asks whether $K\cap L=\varnothing$. **Regular separability** asks whether there is a regular language $S\subseteq\Sigma^*$ such that $K\subseteq S$ and $S\cap L=\varnothing$. In both problems the inputs are the finite descriptions of $K$ and $L$.

Take $\mathbb N$ to include $0$. Let $B=\{\mathtt{0},\mathtt{1}\}$ and let $\nu:B^*\to\mathbb N$ be binary evaluation: $\nu(\varepsilon)=0$, $\nu(w\mathtt{0})=2\nu(w)$, and $\nu(w\mathtt{1})=2\nu(w)+1$ for every $w\in B^*$. Let $\mathcal R$ be the class of languages of reset VASS with final-state acceptance. A **pseudo-$\mathcal R$ predicate** is a subset $P=\nu(D)$ of $\mathbb N$, presented by a reset VASS for a language $D\subseteq B^*$.

An **incrementing automaton** over these predicates has a finite state set $Q$, an initial state $q_0\in Q$, a finite input alphabet $\Sigma$, a finite set of edges $(q,w,m,q')\in Q\times\Sigma^*\times\{0,1\}\times Q$, and a finite set of accepting pairs $(q,P)$ of a state and a pseudo-$\mathcal R$ predicate. It starts at $q_0$ with counter $0$. An edge reads $w$, adds $m$ to the counter, and moves to $q'$, without testing the counter. A word is accepted if some finite run consumes it in full and ends at a state and counter value $q,n$ for which there is an accepting pair $(q,P)$ with $n\in P$. The empty run is allowed. Let $\mathcal I$ be the class of languages given by these automata.

**Theorem.** For pairs of languages from $\mathcal I$, intersection emptiness is decidable, but regular separability is undecidable. The latter remains undecidable when the input pair is promised to consist of disjoint unary languages.

## Depends on

- [Reset vector addition systems with final-state acceptance](reset-vector-addition-systems.md)

## Proof depends on

- [Effective closure properties of reset VASS languages](reset-vass-language-closure.md), in particular rational-transduction closure and the inclusion of regular languages.
- [The infinity problem for reset VASS languages is undecidable](reset-vass-language-infinity-is-undecidable.md)
- [Positive existential arithmetic with reset VASS predicates is decidable](positive-existential-arithmetic-with-reset-vass.md)
- The finite-union transducer form of incrementing-automaton languages and effective inversion and composition of rational transductions (Definition 2.1 and Lemma 3.2 of the source).
- The unary separation criterion for predicates containing all nonpowers of two (Lemma 4.5 of the source), proved below using eventual periodicity of a unary finite automaton.
- Parikh's theorem in the effective regular-language form: from a finite automaton one can compute a semilinear representation of its letter-count vectors (reference [25] in the proof of Lemma 4.10 of the source).

## Proof

Write $a^P=\{a^n:n\in P\}$ for a unary language, and use $T(X)$ for the set of outputs of a transduction $T$ on inputs from $X$. For each accepting pair $(q,P)$, make a transducer with the automaton's control states and sole final state $q$: an edge that reads $w$ and adds $m$ now reads $a^m$ and emits $w$. The original language is the finite union of the resulting $T(a^P)$. Conversely, to accept $T(a^P)$, split transducer edges so each reads at most one $a$, exchange the output label for the automaton's input label, and use the unary input length as the increment. Attach $P$ at every final state. A nondeterministic initial choice realizes a finite union.

**Intersection emptiness.** It suffices to test each pair of summands $T_1(a^{P_1})$ and $T_2(a^{P_2})$. Form the unary transduction $U=T_2^{-1}\circ T_1$, which takes $a^x$ to $a^y$ exactly when $T_1$ on $a^x$ and $T_2$ on $a^y$ can emit the same word. On a transducer for $U$, replace each edge reading $a^i$ and emitting $a^j$ by an edge labeled $b^ic^j$, where $b,c$ are distinct letters. The resulting finite automaton has a word with $x$ occurrences of $b$ and $y$ occurrences of $c$ exactly when $U$ can take $a^x$ to $a^y$.

The set of these pairs $(x,y)$ is effectively semilinear: it is a finite union of sets of the form $\{v_0+\sum_{i=1}^r t_i v_i:t_1,\ldots,t_r\in\mathbb N\}$, with $r\geq 0$ and $v_0,\ldots,v_r\in\mathbb N^2$. Each such set gives a positive existential arithmetic formula using two coordinate equalities, with multiplication by fixed coefficients expressed by repeated addition. A finite disjunction gives a formula $\phi_U(x,y)$ for the whole set; if the union has no summands, use a false formula. The two languages intersect exactly when the following decidable sentence is true:

$$
\exists x\,\exists y\;\bigl(P_1(x)\land P_2(y)\land\phi_U(x,y)\bigr).
$$

**Regular separability.** Let $2^{\mathbb N}=\{2^n:n\in\mathbb N\}$. Every infinite regular unary language contains all $a^{m+dn}$ for some $m\geq 0$, $d\geq 1$, and all $n\geq 0$: an accepting state on the eventual cycle of a deterministic unary automaton recurs periodically. Such a progression meets an open interval between consecutive powers of two once the interval starts beyond $m$ and contains at least $d$ consecutive integers. Thus, whenever $\mathbb N\setminus 2^{\mathbb N}\subseteq S_1\subseteq\mathbb N$, the unary languages $a^{S_0}$ and $a^{S_1}$, for $S_0\subseteq\mathbb N$, are regularly separable exactly when $S_0$ is finite and disjoint from $S_1$. In the finite disjoint case, $a^{S_0}$ itself is a separator.

Given a reset VASS language $D$, a rational transduction computes $E=\{\mathtt{1}\mathtt{0}^{|w|}:w\in D\}$, where $|w|$ is word length. This language is infinite exactly when $D$ is infinite, since there are only finitely many words of bounded length over a finite alphabet. Put $P_0=\nu(E)\subseteq 2^{\mathbb N}$ and $P_1=\mathbb N\setminus 2^{\mathbb N}$. Both are pseudo-$\mathcal R$ predicates: for $P_1$, use the regular binary language $\{\mathtt{0}\}\cup\mathtt{1}B^*\mathtt{1}B^*$, which includes a representation of zero. Each $a^{P_i}$ is accepted by a one-state incrementing automaton that adds $1$ per letter and tests $P_i$ at acceptance. These languages are always disjoint and, by the unary criterion, regularly separable exactly when $P_0$ is finite. Binary evaluation on $\mathtt{1}\mathtt{0}^*$ is injective, so a separability algorithm on these pairs would decide whether $D$ is infinite.

## Remarks

The same source gives the opposite decidability pattern in Theorem 5.2. Let $\mathcal H$ be the class of languages of higher-order pushdown automata of any finite order. For pairs with one language from $\mathcal H$ and the other from incrementing automata over predicates of the form $(\mathbb N\setminus 2^{\mathbb N})\cup\{2^{\nu(w)}:w\in D\}$, presented by higher-order pushdown automata for binary languages $D\in\mathcal H$, regular separability is decidable but intersection emptiness is undecidable.

## Sources

- R. S. Thinniyam and G. Zetzsche, [Regular Separability and Intersection Emptiness are Independent Problems](https://arxiv.org/html/1908.04038v1), FSTTCS 2019, [published proceedings version](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51). Numbering from arXiv:1908.04038v1: Section 2 (binary evaluation and Problems 2.3–2.4), Definition 3.1 and Lemma 3.2, Theorem 4.1 and Lemmas 4.5–4.6 and 4.8–4.10; Section 5, Definition 5.1 and Theorem 5.2 for the converse example.
