# Shortest-path selections and the even-configuration argument

Specify the shortest-path selections quantified over in Carayol and Serre's Theorem 3. For a single pushdown automaton this includes selections that keep only some shortest first steps, rather than the full set of marks. The expansion needs source-backed conditions on the marked and unmarked copies of each edge label and on the configurations required to have a marked move. It must identify exactly which selections the zero tests cover.

## Proof sketch in the source

One marked switch need not disclose a tie between two equally fast popping states. The authors use push-mode configurations for which all three stack-component sums $k_1,k_2,k_3$ are even. These configurations can be identified by tracking parity from the empty stack. The counters are now $(k_1-k_3)/2$ and $(k_2-k_3)/2$; to update them, make two identical pushes.

For the first zero test the proof considers an even-length sequence of pushes of $(2,3,2)$. At its endpoint the switches to $p_1$ and $p_3$ may both be marked. If only the first is marked, the test looks for a marked switch to $p_3$ after one push of $(3,3,2)$; if only the third is marked, it looks for a marked switch to $p_1$ after one push of $(1,3,2)$. The comparison before and after this extra push uses evenness to detect equality. The authors then use the analogous second zero test in the halting simulation.

## Depends on

- [Full shortest-path marking](full-shortest-path-marking.md)
- [MSO theory of an edge-labelled graph](mso-theory-of-an-edge-labelled-graph.md)

## Proof depends on

- [Two counters encoded by a stack of triples](two-counters-encoded-by-a-stack-of-triples.md)
- [Two-counter machines are universal](../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Informally uses

- [Two-counter halting in one fully marked pushdown graph](two-counter-halting-in-a-fully-marked-graph.md)

## Sources

- A. Carayol and O. Serre, [“Marking shortest paths on pushdown graphs does not preserve MSO decidability”](https://doi.org/10.1016/j.ipl.2016.04.015), *Information Processing Letters* 116 (2016), 638–643; [arXiv:1510.04000v2](https://arxiv.org/abs/1510.04000v2), §2.1, pp. 5–6 (well-formed markings), and §3, Theorem 3 and its proof, pp. 8–9 (even configurations and tests).
