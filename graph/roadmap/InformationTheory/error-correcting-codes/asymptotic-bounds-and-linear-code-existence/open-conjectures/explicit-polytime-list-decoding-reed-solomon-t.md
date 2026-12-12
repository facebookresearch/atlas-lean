# Explicit Reed–Solomon codes list decodable to capacity in polynomial time

Is there a deterministic polynomial-time choice of evaluation points, over fields of size polynomial in the length, whose Reed–Solomon codes of rate $R$ are list decodable from a $1-R-\varepsilon$ fraction of errors with polynomial list size, by a polynomial-time algorithm? In the cited refereed sources, efficient decoding reaches only $1-\sqrt{R}$.

For a prime power $q$, distinct $\alpha_1,\dots,\alpha_n\in\mathbb{F}_q$ and $1\le k\le n$, the Reed–Solomon code is

$$
\mathrm{RS}_q(\alpha,k)=\bigl\{(f(\alpha_1),\dots,f(\alpha_n)) : f\in\mathbb{F}_q[X],\ \deg f<k\bigr\}.
$$

A code $C\subseteq\mathbb{F}_q^n$ is $(\rho,L)$-list decodable if every Hamming ball of radius $\rho n$ in $\mathbb{F}_q^n$ contains at most $L$ codewords. Fix a rate $R\in(0,1)$ and $\varepsilon\in(0,1-R)$, set $k=\lceil Rn\rceil$ and $\rho=1-R-\varepsilon$. Since $k\le Rn+1$, for every $n>2/\varepsilon$ the radius satisfies $\rho n\le n-k-\tfrac{\varepsilon}{2}n$, so it stays a fixed fraction $\tfrac{\varepsilon}{2}$ of the length below the trivial radius $n-k$. The question asks whether there exist a constant $c$ and deterministic algorithms $\mathsf{Gen}$ and $\mathsf{Dec}$ such that, for every sufficiently large $n$:

1. $\mathsf{Gen}(1^n)$ runs in time $n^{c}$ and outputs a prime power $q\le n^{c}$ and distinct points $\alpha_1,\dots,\alpha_n\in\mathbb{F}_q$;
2. the code $\mathrm{RS}_q(\alpha,k)$ is $(\rho,\,n^{c})$-list decodable;
3. $\mathsf{Dec}$, given $y\in\mathbb{F}_q^n$, runs in time $n^{c}$ and outputs every codeword within Hamming distance $\lfloor\rho n\rfloor$ of $y$.

Items 1 and 2 alone, an explicit combinatorial version, are also open. The constant $c$ may depend on $R$ and $\varepsilon$. The evaluation set must be chosen with care: some Reed–Solomon codes, for example full-length codes over suitable fields, are not list decodable with polynomial list size at radii beyond the Johnson radius $1-\sqrt{R}$.

## What would settle it

An explicit family of evaluation sets meeting items 1–3 settles the question positively. A proof that no evaluation set chosen in polynomial time, over fields of polynomial size, satisfies item 2, or that item 3 is infeasible in polynomial time under a standard assumption, would settle it negatively.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status.

The Guruswami–Sudan algorithm decodes every Reed–Solomon code up to radius $1-\sqrt{R}$ in polynomial time. Brakensiek, Gopi and Makam show that generic Reed–Solomon codes, over exponentially large fields, are list decodable up to capacity; Alrabiah, Guruswami and Li, and independently Guo and Zhang, show the same for randomly chosen evaluation points over fields of linear and polynomial size respectively. These results are non-explicit and give no efficient decoder. Explicit codes that do reach capacity with efficient decoding, such as folded Reed–Solomon codes (Guruswami and Rudra), are not Reed–Solomon codes. Guruswami and Rudra, and Ben-Sasson, Kopparty and Radhakrishnan, show limits to list decoding particular Reed–Solomon codes beyond the Johnson radius.

Jeronimo (arXiv:2609.05870v1, an unrefereed September 2026 preprint) claims that for every fixed $\gamma>0$, every sufficiently large $n$, every prime $q\ge n$ and every $k\le(1-\gamma)n$, a deterministic algorithm finds all codewords of a Reed–Solomon code on an arbitrary evaluation set within relative distance $1-k/n-\gamma$ in time $q^{O_\gamma(1)}$, with list size $n^{O_\gamma(1)}$; over prime fields of polynomial size this would answer the question positively. As of 2026-12-12, no refereed acceptance is verified, and this page does not rely on it.

## Depends on

- [List-decodable code](../../list-decoding/is-list-decodable.md)

## Proof depends on

None.

## Background

- [Reed–Solomon codes are list decodable up to the Johnson radius](../../list-decoding/card-le-of-agree-ge.md)
- [Alrabiah-Guruswami-Li: randomly punctured RS codes achieve capacity over linear-size fields](../../generic-reed-solomon-list-decoding-capacity/random-reed-solomon-codes-list-decodable-over-linear-fields.md)
- [Guo-Zhang: randomly punctured RS codes achieve capacity over polynomial-size fields](../../generic-reed-solomon-list-decoding-capacity/random-reed-solomon-codes-list-decodable-over-polynomial-fields.md)
- [Guruswami-Rudra: folded Reed-Solomon codes achieve list-decoding capacity](../../folded-reed-solomon-and-multiplicity-codes/guruswami-rudra-folded-reed-solomon-capacity.md)

## Sources

- Venkatesan Guruswami and Madhu Sudan, "Improved Decoding of Reed–Solomon and Algebraic-Geometry Codes", *IEEE Transactions on Information Theory* 45(6) (1999), https://doi.org/10.1109/18.782097.
- Venkatesan Guruswami and Atri Rudra, "Explicit Codes Achieving List Decoding Capacity: Error-Correction With Optimal Redundancy", *IEEE Transactions on Information Theory* 54(1) (2008), https://doi.org/10.1109/TIT.2007.911222.
- Omar Alrabiah, Venkatesan Guruswami and Ray Li, "Randomly punctured Reed–Solomon codes achieve list-decoding capacity over linear-sized fields", arXiv:2304.09445v1 (2023), https://arxiv.org/abs/2304.09445v1 (poses explicit constructions as open).
- Venkatesan Guruswami and Atri Rudra, "Limits to List Decoding Reed–Solomon Codes", *IEEE Transactions on Information Theory* 52(8) (2006).
- Fernando Granha Jeronimo, "Algorithmic List Decoding at Capacity and Optimal Proximity Gaps for Reed-Solomon Codes", arXiv:2609.05870v1 (2026), https://arxiv.org/abs/2609.05870v1 (unrefereed preprint).
