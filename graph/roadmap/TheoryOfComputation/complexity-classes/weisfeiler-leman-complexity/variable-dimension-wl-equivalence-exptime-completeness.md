# Is unrestricted variable-dimension WL equivalence EXPTIME-complete?

This is the statement that the
[variable-dimension Weisfeiler–Leman equivalence language](wl-equivalence-language.md), the set of
codes $\langle G, H, k\rangle$ of finite simple uncolored graphs $G$ and $H$ and a binary dimension
$k \ge 2$ such that $G$ and $H$ are $k$-dimensional Weisfeiler–Leman equivalent, is EXPTIME-complete
in the [finite multitape model with full-tape binary output](../time-and-space-classes-on-multi-tape-machines/finite-multitape-word-computations.md).
That is, two things hold. First, some machine of that model and natural numbers $c$ and $d$ decide
the language: on every input word of length $L$ the machine halts within $2^{c(L+1)^d}$ steps with
the one-bit word $1$ if the input is in the language and $0$ otherwise. Second, every language decided in
this way reduces to it: for each such language there are a machine of that model and natural
numbers $c'$ and $d'$ such that on every input word of length $L$ the machine halts within
$c'(L+1)^{d'}$ steps with an output word, which is in the variable-dimension language exactly when
the input is in the other language. Malformed words are not members of the language.

Berkholz writes that "Regarding the classical complexity, $L^k$-equivalence as well as
$C^k$-equivalence is complete for polynomial time [9], but it is an open problem whether the
problems are complete for EXPTIME when $k$ is part of the input" (Section 4). Seppelt writes that
"Theorem 5 is a first step towards resolving a question posed by Berkholz [7]: Is the decision
problem in Theorem 5 EXPTIME-complete?" (Section 1, p. 82:3). His Theorem 5 and Theorem 19 of
Lichter, Raßmann and Schweitzer give the
[coNP-hardness of deciding $k$-dimensional Weisfeiler–Leman equivalence with $k$ in the input](wl-equivalence-conp-hard.md).
A 2026 preprint claims a proof of the statement:
OpenAI, "Variable-dimension Weisfeiler–Leman equivalence on general and subcubic graphs", writes
"Deciding joint-update k-dimensional Weisfeiler–Leman equivalence is EXPTIME-complete when the two
graphs are given by explicit adjacency matrices and $k \ge 2$ is encoded in binary" (abstract) and
states as its Theorem 1.1 "Both WL-Equiv and Subcubic-WL-Equiv are EXPTIME-complete under
deterministic polynomial-time many-one reductions" (Section 1).

## Depends on

- [The variable-dimension Weisfeiler–Leman equivalence language](wl-equivalence-language.md)
- [Finite multitape computations with full-tape binary output](../time-and-space-classes-on-multi-tape-machines/finite-multitape-word-computations.md)

## Sources

- C. Berkholz, "Lower bounds for existential pebble games and k-consistency tests", *Logical Methods in Computer Science* 9(4:2) (2013), 1–23, Section 4, <https://doi.org/10.2168/LMCS-9(4:2)2013>. The full version of the paper in the 27th Annual IEEE Symposium on Logic in Computer Science (LICS 2012), 25–34, <https://doi.org/10.1109/LICS.2012.14>.
- T. Seppelt, "An Algorithmic Meta Theorem for Homomorphism Indistinguishability", 49th International Symposium on Mathematical Foundations of Computer Science (MFCS 2024), LIPIcs 306 (2024), 82:1–82:19, Section 1, p. 82:3, <https://doi.org/10.4230/LIPIcs.MFCS.2024.82>.
- M. Lichter, S. Raßmann and P. Schweitzer, "Computational Complexity of the Weisfeiler-Leman Dimension", 33rd EACSL Annual Conference on Computer Science Logic (CSL 2025), LIPIcs 326 (2025), 13:1–13:22, Section 5 (Theorem 19), p. 13:13, <https://doi.org/10.4230/LIPIcs.CSL.2025.13>.
- OpenAI, "Variable-dimension Weisfeiler–Leman equivalence on general and subcubic graphs", preprint, September 25, 2026, abstract and Theorem 1.1 (Section 1), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variable-dimension-Weisfeiler-Leman-equivalence-on-general-and-subcubic-graphs-September-25-2026/paper.pdf>.
