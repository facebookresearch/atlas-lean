# Alternating space is contained in exponential deterministic time

Fix a finite input alphabet $\Sigma$ not containing the blank symbol $\sqcup$. A deterministic Turing machine $\mathcal M = \langle Q, \Sigma, \Gamma, \delta, q_0, q_{\mathrm{accept}}, q_{\mathrm{reject}} \rangle$ (with finite state set $Q$, finite tape alphabet $\Gamma \supseteq \Sigma \cup \{\sqcup\}$, transition function $\delta : Q \times \Gamma \to Q \times \Gamma \times \{L, R\}$, initial state $q_0 \in Q$, and distinct halting states $q_{\mathrm{accept}}, q_{\mathrm{reject}} \in Q$) *decides* a language $L \subseteq \Sigma^*$ when it halts on every input $w \in \Sigma^*$ and accepts precisely the words in $L$. For a function $g : \mathbb N \to \mathbb R_{\ge 0}$, the machine $\mathcal M$ is *$g$-time bounded* if it halts on every $w \in \Sigma^*$ after at most $g(|w|)$ steps, and *$O(g(n))$-time bounded* if it is $h$-time bounded for some $h : \mathbb N \to \mathbb R_{\ge 0}$ with $h(n) = O(g(n))$ (that is, $\exists c > 0\ \exists n_0 \in \mathbb N\ \forall n > n_0 : h(n) \le c \cdot g(n)$). The deterministic time class $\mathrm{DTime}(g(n))$ is the set of all languages $L \subseteq \Sigma^*$ decided by some $O(g(n))$-time bounded deterministic Turing machine, and deterministic exponential time is

$$
\mathrm{ExpTime} = \bigcup_{d \ge 1} \mathrm{DTime}(2^{n^d}).
$$

For every function $f : \mathbb N \to \mathbb R_{\ge 0}$ satisfying $f(n) \ge \log n$ for $n \ge 1$,

$$
\mathrm{ASpace}(f) \subseteq \mathrm{DTime}(2^{O(f)}),
$$

where $\mathrm{DTime}(2^{O(f)})$ denotes languages in $\mathrm{DTime}(2^{h(n)})$ for some $h(n) = O(f(n))$. In particular,

$$
\mathrm{APSpace} \subseteq \mathrm{ExpTime}.
$$

## Remarks

The source's claims beyond the statement above. Lecture 16 also proves the converse inclusion $\mathrm{DTime}(2^{O(f)}) \subseteq \mathrm{ASpace}(f)$ when $f(n) \ge \log n$ is space-constructible (Theorem 16.10, slides 22–24) and states the equalities $\mathrm{AL} = \mathrm{P}$ and $\mathrm{APSpace} = \mathrm{ExpTime}$ (Corollary 16.11, slide 25). Lecture 5 writes $\mathrm{Exp}$ as a synonym for $\mathrm{ExpTime}$ (slides 10–11) and notes that exponential time classes are robust under multi-tape and two-way tape variants (slides 19–20). The deterministic configuration-graph simulation of Theorem 16.9 (Lecture 16, slide 21) refers to Lecture 9 (Theorem 9.7 and slides 9–11), whose configuration bound ($|Q| \cdot n \cdot f(n) \cdot |\Gamma|^{f(n)} = 2^{O(f(n))}$ for $f(n) \ge \log n$) uses a read-only input tape with head position $p_1 \le n$ and a work tape (without explicit endmarkers). The slides write $\mathbb R^+$ for the codomain of time and space bounds (Lecture 5, Definitions 5.1 and 5.7; Lecture 16, Definitions 16.3–16.4) and write $f(n) \ge \log n$ without the explicit $n \ge 1$ qualification (Lecture 16, Theorem 16.9, slide 21); this page writes $\mathbb R_{\ge 0}$ and adds $n \ge 1$.

## Depends on

- [Alternating Turing machine and acceptance](alternating-turing-machine.md)
- [Alternating space complexity classes ASpace and APSpace](alternating-space-classes.md)

## Proof depends on

None.

## Sources

- Markus Krötzsch, *Complexity Theory*, Lecture 16: Alternation, TU Dresden, lecture slides of 9 December 2019, <https://iccl.inf.tu-dresden.de/w/images/c/cb/CT2019-Lecture-16-print.pdf>: Theorem 16.9 (slide 21) and Corollary 16.11 (slide 25).
- Markus Krötzsch, *Complexity Theory*, Lecture 9: Space Complexity, TU Dresden, lecture slides of 12 November 2019, <https://iccl.inf.tu-dresden.de/w/images/1/10/CT2019-Lecture-09-print.pdf>: Theorem 9.5 note (slide 7), Number of Possible Configurations (slide 9), Configuration Graphs (slide 10) and Theorem 9.7 (slides 8 and 11).
- Markus Krötzsch, *Complexity Theory*, Lecture 5: Time Complexity and Polynomial Time, TU Dresden, lecture slides of 29 October 2019, <https://iccl.inf.tu-dresden.de/w/images/a/a0/CT2019-Lecture-05-print.pdf>: Definitions 5.1(1), 5.3, 5.5(1), 5.7(1) and Notation 5.6 (slides 4, 5, 7, 8), definition of $\mathrm{ExpTime}$ (slides 10–11) and robustness remark (slides 19–20).
- Markus Krötzsch, *Complexity Theory*, Lecture 2: Turing Machines and Languages, TU Dresden, lecture slides of 21 October 2019, <https://iccl.inf.tu-dresden.de/w/images/7/7a/CT2019-Lecture-02-print.pdf>: Definitions 2.2 and 2.5 (slides 3 and 7, deterministic Turing machines and decidability).
