# The SSCC TBox of a quadrant tiling instance

Let $P = (T, H, V)$ be a [quadrant tiling instance](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md): a finite set $T$ of tile types and relations $H, V \subseteq T \times T$. Take pairwise distinct concept names $A_t$ for $t \in T$ and $A_{ij}$ for $i, j \in \{0, 1\}$, and pairwise distinct role names $h$, $v$, $h_i$, $v_j$ and $r_{ij}$ for $i, j \in \{0, 1\}$. Concepts, successor restrictions $\mathrm{succ}(\mathit{con})$, concept inclusions and transitivity axioms $\mathrm{trans}(r)$ are those of $\mathcal{SSCC}$, the extension of [ALCSCC](the-description-logic-alcscc.md) by transitivity axioms; in a successor restriction the complement $s^c$ of a set term $s$ is taken relative to $\mathcal U$. Write $C \sqcup D$ for $\neg(\neg C \sqcap \neg D)$, $\top$ for $A \sqcup \neg A$ with $A$ a concept name, and $\bot$ for $\neg\top$; an empty disjunction $\bigsqcup$ stands for $\bot$ and an empty conjunction $\bigsqcap$ for $\top$.

The *SSCC TBox of $P$* is the finite set $\mathcal T_P$ of the following concept inclusions and transitivity axioms, for all $t \in T$ and all $i, j \in \{0, 1\}$, in groups named as in the source.

(successors):

$$
\top \sqsubseteq \bigsqcup_{t' \in T} A_{t'} \sqcap \bigsqcap_{t', t'' \in T,\ t' \neq t''} \neg(A_{t'} \sqcap A_{t''}), \qquad \top \sqsubseteq \mathrm{succ}(|h| = 1) \sqcap \mathrm{succ}(|v| = 1).
$$

(matching):

$$
A_t \sqsubseteq \mathrm{succ}\Big(h \subseteq \bigsqcup_{(t, t') \in H} A_{t'}\Big), \qquad A_t \sqsubseteq \mathrm{succ}\Big(v \subseteq \bigsqcup_{(t, t') \in V} A_{t'}\Big).
$$

(super):

$$
\mathrm{trans}(r_{ij}), \qquad \top \sqsubseteq \mathrm{succ}(h_i \subseteq r_{ij}), \qquad \top \sqsubseteq \mathrm{succ}(v_j \subseteq r_{ij}).
$$

The partition inclusion for the concept names $A_{00}, A_{01}, A_{10}, A_{11}$:

$$
\top \sqsubseteq \bigsqcup_{k, l \in \{0, 1\}} A_{kl} \sqcap \bigsqcap_{(k, l) \neq (k', l')} \neg(A_{kl} \sqcap A_{k'l'}).
$$

(local):

$$
A_{ij} \sqsubseteq \mathrm{succ}(h \subseteq A_{(1-i)j}) \sqcap \mathrm{succ}(v \subseteq A_{i(1-j)}), \qquad A_{ij} \sqsubseteq \mathrm{succ}(h = h_i) \sqcap \mathrm{succ}(v = v_j).
$$

$(\star)$:

$$
\top \sqsubseteq \mathrm{succ}(|h^c \cap v^c| = 1).
$$

The only transitivity axioms of $\mathcal T_P$ are $\mathrm{trans}(r_{ij})$ for $i, j \in \{0, 1\}$. A model of $\mathcal T_P$ is, as for every $\mathcal{SSCC}$ TBox, a finitely branching interpretation that satisfies its concept inclusions and interprets each $r_{ij}$ as a transitive relation.

## Remarks

The source introduces $\mathcal T_P$ with "We show how to reduce the solvability of a tiling problem $P$ (cf. Definition 7.19) to the consistency of a restricted $\mathcal{SSCC}$ TBox $\mathcal T_P$. Adapting the reduction introduced in [64], we introduce concept names $A_t$ for $t \in T$ and role names $h$ and $v$ meant to capture the matching conditions of $P$." (p. 128), where [64] is I. Horrocks, U. Sattler and S. Tobies, "Practical reasoning for very expressive description logics", *Logic Journal of the IGPL* 8(3), 2000, pp. 239–263. It describes the partition inclusion only as follows: "Then, we partition the domain with four concept names $A_{ij}$ with $i, j \in \{0, 1\}$ using a similar CI as the one used in (successors)." (p. 129). It writes (super) with "where $r \sqsubseteq s$ is an abbreviation for $\top \sqsubseteq \mathrm{succ}(r \subseteq s)$" (p. 129). It writes (successors) and (local) with one successor restriction around a conjunction, as in "$\top \sqsubseteq \mathrm{succ}(|h| = 1 \wedge |v| = 1)$" (p. 128), while its successor restrictions take a single constraint: "if $\mathfrak{con}$ is a set or numerical constraint of QFBAPA using role names and already defined $\mathcal{ALCSCC}$ concept descriptions over $(N_C, N_R)$ as (set) variables, then $\mathrm{succ}(\mathfrak{con})$ is an $\mathcal{ALCSCC}$ concept description over $(N_C, N_R)$." (Definition 3.3, p. 35). The page writes each such restriction as the conjunction of two successor restrictions, writes the partition inclusion in the form of the first inclusion of (successors), and adds the readings of an empty disjunction as $\bot$ and of an empty conjunction as $\top$.

## Depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [The description logic ALCSCC](the-description-logic-alcscc.md)
- [Set Term](set-term.md)

## Proof depends on

None.

## Sources

- F. De Bortoli, *Complexity and Expressive Power of Description Logics with Numerical Constraints*, doctoral thesis, Technische Universität Dresden, 2025 (submitted 8 May 2025, defended 11 August 2025), <https://nbn-resolving.org/urn:nbn:de:bsz:14-qucosa2-989517>, read in the PDF published on Qucosa under CC BY 4.0, with its printed page numbers: §9.4, paragraph "Transitive roles", (successors) and (matching) on p. 128, and (super), the partition of the domain, (local) and $(\star)$ on p. 129; §3.2, Definition 3.3, p. 35 (successor restrictions); §9.1, p. 112 (TBoxes, models and consistency).
- F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, "Concrete Domains Meet Expressive Cardinality Restrictions in Description Logics", in *Automated Deduction – CADE 30*, Lecture Notes in Artificial Intelligence 15943, Springer, 2025, pp. 676–695, <https://doi.org/10.1007/978-3-031-99984-0_35> (open access, CC BY 4.0): §3, p. 680 ($\sqcup$ and $\top$); §6, p. 691 (transitivity axioms and $\mathcal{SSCC}$). Its extended version, arXiv:2505.21103v1, <https://arxiv.org/abs/2505.21103v1>, an unrefereed preprint, prints the same construction in Appendix C.2, pp. 28–29.
