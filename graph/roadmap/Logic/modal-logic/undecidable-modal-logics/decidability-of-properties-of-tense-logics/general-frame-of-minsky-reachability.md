# The general frame of the configurations a Minsky program reaches

Let $M$ be a [deterministic two-register Minsky program](../../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-register-minsky-programs-and-reachability.md) and $\langle s, n, m\rangle \in \mathbb{N}^3$ a configuration, and let

$$
\mathrm{Reach} = \{\langle t, k, l\rangle \in \mathbb{N}^3 : M : \langle s, n, m\rangle \to \langle t, k, l\rangle\}
$$

be the set of configurations that $M$ reaches from $\langle s, n, m\rangle$ in finitely many steps, possibly none. Take pairwise distinct points $a_i$, $b_i$ and $c_i$ for $i \in \mathbb{N}$, and $a'$, $b'$ and $b''$, none of which is a configuration, and let $C = \{c_i : i \in \mathbb{N}\}$. The *general frame of $M$ and $\langle s, n, m\rangle$* is the triple $\mathbb{F} = (W, R, A)$ where

- $W = \mathrm{Reach} \cup \{a_i, b_i, c_i : i \in \mathbb{N}\} \cup \{a', b', b''\}$;
- $R$ is the transitive closure of the union of the relations $\{(c_i, c_j) : j < i\}$, $\{(a_i, a_j) : j < i\} \cup \{(a', a_0)\}$, $\{(b_i, b_j) : j < i\} \cup \{(b', b_0), (b', b'')\}$ and $\{(x, c_t), (x, a_k), (x, b_l), (x, x) : x = \langle t, k, l\rangle \in \mathrm{Reach}\}$;
- $A$ is the set of the subsets $U \subseteq W$ such that $U \cap C$ is finite or $C \setminus U$ is finite.

The set $A$ is closed under intersection, complement in $W$, $R[\cdot]$ and $R^{-1}[\cdot]$, so $\mathbb{F}$ is a [general frame](general-frames-for-tense-logic.md).

## Remarks

The source's Definition 3.1 (p. 194) introduces the general frame $\mathbb{F} = (W, R, A)$. Its set of points is $W = \{\langle t, k, l\rangle : \langle s, n, m\rangle \rightsquigarrow \langle t, k, l\rangle\} \cup \{a_n, b_n, c_n : n < \omega\} \cup \{a', b', b''\}$. Its relation $R$ is the transitive closure of the union of four relations: $\{(c_i, c_j) : j < i < \omega\}$; $\{(a_i, a_j) : j < i < \omega\} \cup \{(a', a_0)\}$; $\{(b_i, b_j) : j < i < \omega\} \cup \{(b', b_0), (b', b'')\}$; and $\{(\langle t, k, l\rangle, c_t), (\langle t, k, l\rangle, a_k), (\langle t, k, l\rangle, b_l), (\langle t, k, l\rangle, \langle t, k, l\rangle) : \langle s, n, m\rangle \rightsquigarrow \langle t, k, l\rangle\}$. Its admissible sets are $A = \{U \subseteq W : U \text{ is finite or cofinite on } \{c_i : i \in \omega\}\}$. The source remarks that $A$ is plainly closed under $\cap$, $W \setminus (\cdot)$, $R[\cdot]$ and $R^{-1}[\cdot]$, which makes $\mathbb{F}$ a general frame.

On p. 193 the source fixes, by its Theorem 2.4, a Minsky machine $\mathsf{M}$ and a configuration $\langle s, n, m\rangle$ of it for which $\{\langle t, k, l\rangle : \mathsf{M} : \langle s, n, m\rangle \rightsquigarrow \langle t, k, l\rangle\}$ is undecidable. On the same page it takes all its Minsky machines to be deterministic: no state $t$ has more than one instruction acting on it.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [General frames for tense logic](general-frames-for-tense-logic.md)

## Proof depends on

None.

## Sources

- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in M. Bílková, M. Gattinger, I. van der Giessen, M. Girlando and Y. Wang (eds.), *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), the copy the DOI resolves to, which carries the EPTCS page numbers used here: Section 2, paragraph "Minsky machines", p. 193, Section 3, p. 193, and Definition 3.1, p. 194.
