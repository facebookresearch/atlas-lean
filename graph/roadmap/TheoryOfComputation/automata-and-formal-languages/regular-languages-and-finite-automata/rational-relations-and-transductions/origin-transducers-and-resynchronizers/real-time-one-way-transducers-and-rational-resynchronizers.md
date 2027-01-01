# Real-time one-way transducers and rational resynchronizers

Let $\Sigma$ and $\Gamma$ be finite disjoint input and output alphabets. In the one-way-transducer model of Bose–Krishna–Muscholl–Penelle–Puppis, every transition consumes one letter $a\in\Sigma$ and chooses an output word from a regular language attached to that transition; an accepting state may choose a separate final output from its attached regular language. Thus a successful run on a nonempty input $a_1\cdots a_n$ produces

$$v_1\cdots v_n v_{n+1},$$

where $v_i$ is produced while reading $a_i$ and $v_{n+1}$ is the final output. Such a transducer is *real-time* when both the partial outputs produced on transitions and the separate final outputs have bounded length. The explicit-transition presentation of Filiot–Jecker–Löding–Winter attaches one fixed finite output word to each transition, and a transition may read a longer block of input, such as $ab$. The pages below use a normal form of it, which is a convention of this page: a transition that reads a nonempty block of $j$ letters is replaced by $j$ steps through new states, each reading one letter, and its output word is written on the last of these steps; every accepting state carries one fixed finite final output. After this change every transition reads exactly one input letter, and a finite device has a common bound on all its output words, including the final word $v_{n+1}$.

For a nonempty input, the corresponding *synchronized word* is

$$a_1v_1\cdots a_nv_nv_{n+1}.$$

The letters of $v_i$ have origin $i$, and the separate final output $v_{n+1}$ is placed after the last input letter and has origin $n$. We use synchronized words only for nonempty inputs. For an empty input there is no consumed input position to carry the origin of a nonempty final output, so a theorem using this presentation must state its empty-input convention separately.

A transducer is *functional* if its classical input-output relation is a partial function. A *resynchronization* relates origin graphs with the same input word and the same output word. A *rational resynchronizer* is a one-way transducer over $\Sigma\uplus\Gamma$ whose input and output synchronized words have the same projections onto $\Sigma$ and onto $\Gamma$. Filiot–Jecker–Löding–Winter additionally require a resynchronizer to contain every identity pair; Bose–Krishna–Muscholl–Penelle–Puppis explicitly omit that restriction, and the pages below use their convention. For a set $S$ of origin graphs, $R(S)$ consists of the graphs obtained by applying $R$ to members of $S$. Write $T_1\subseteq_o S$ when every origin graph realized by $T_1$ belongs to $S$. The rational-resynchronizer synthesis problem asks, given $T_1,T_2$, whether there is such an $R$ with $T_1\subseteq_o R(T_2)$.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Rational relations and transducers](../part-01/rational-relations-and-transducers.md)

## Sources

- S. Bose, S. N. Krishna, A. Muscholl, V. Penelle and G. Puppis, “On Synthesis of Resynchronizers for Transducers”, in *44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019)*, LIPIcs 138, paper 69, pp. 69:1–69:14, 2019, doi:[10.4230/LIPIcs.MFCS.2019.69](https://doi.org/10.4230/LIPIcs.MFCS.2019.69): Sections 2–3, especially pp. 69:2–69:5, for one-way transducers, functionality, origin graphs, synchronized words and rational resynchronizers; p. 69:8 for origin containment; p. 69:10 for “real-time” as bounded output per consumed input symbol.
- E. Filiot, I. Jecker, C. Löding and S. Winter, “On Equivalence and Uniformisation Problems for Finite Transducers”, in *43rd International Colloquium on Automata, Languages, and Programming (ICALP 2016)*, LIPIcs 55, paper 125, pp. 125:1–125:14, 2016, doi:[10.4230/LIPIcs.ICALP.2016.125](https://doi.org/10.4230/LIPIcs.ICALP.2016.125): Sections 2–3, especially pp. 125:5–125:9, for the explicit transducer model, final outputs, real-time transitions, synchronizations and the identity-containing resynchronizer convention.
