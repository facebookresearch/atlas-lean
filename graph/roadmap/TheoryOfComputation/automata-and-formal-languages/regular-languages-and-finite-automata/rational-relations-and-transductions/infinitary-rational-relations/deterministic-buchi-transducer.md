# Deterministic Büchi transducer

A deterministic Büchi transducer is a finite-state reader of several words in which the current state specifies which tape may advance.

Fix $k \ge 1$ and finite alphabets $\Sigma_1,\ldots,\Sigma_k$. Such a transducer consists of a finite state set $Q$, an initial state $q_0 \in Q$, a set of accepting states $F \subseteq Q$, a partition $Q=Q_1\sqcup\cdots\sqcup Q_k$, and a partial transition function from the pairs $(q,a)$ with $q\in Q_j$ and $a\in\Sigma_j\cup\{\varepsilon\}$ to $Q$. At $q\in Q_j$, a letter transition reads that letter on tape $j$ and no letter on any other tape. If the transition on $\varepsilon$ is defined at $q$, no letter transition is defined at $q$; the $\varepsilon$ transition reads nothing.

The relation $R_\omega(A)\subseteq\Sigma_1^\omega\times\cdots\times\Sigma_k^\omega$ recognized by a transducer $A$ consists of those tuples read by an infinite run from $q_0$ that visits $F$ infinitely often. To read the tuple, the concatenation of the labels read on each tape must give that tape's entire infinite word; an infinite path that consumes only a finite prefix of a tape does not read a tuple of infinite words.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)

## Sources

- C. Löding and C. Spinrath, *Decision Problems for Subclasses of Rational Relations over Finite and Infinite Words*, DMTCS 21(3), 2019, Article 4, [doi:10.23638/DMTCS-21-3-4](https://doi.org/10.23638/DMTCS-21-3-4), [arXiv:1803.06140v5](https://arxiv.org/abs/1803.06140v5), Section 2.1 (deterministic transitions and Büchi acceptance).
