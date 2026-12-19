# Alternating space complexity classes ASpace and APSpace

To measure space complexity, extend the single-tape [alternating Turing machine](alternating-turing-machine.md) ($\delta : Q \times \Gamma \to \mathcal P(Q \times \Gamma \times \{L, R\})$) to a *space-bounded alternating Turing machine* with $1 + k$ tapes ($k \ge 1$) over an input alphabet $\Sigma$ and tape alphabet $\Gamma \supseteq \Sigma \cup \{\sqcup, \vdash, \dashv\}$ (with blank $\sqcup$ and left and right endmarkers $\vdash, \dashv \notin \Sigma$):

- Tape $0$ is a dedicated **read-only input tape** holding $\vdash w \dashv$ on input $w \in \Sigma^*$ (cells $0$ and $|w| + 1$ hold $\vdash$ and $\dashv$, and cells $1, \ldots, |w|$ hold $w$). Its head starts on $\vdash$, cannot overwrite any cell, and stays within the endmarked input (it never moves left of $\vdash$ or right of $\dashv$, so its position lies in $\{0, \ldots, |w| + 1\}$).
- Tapes $1, \ldots, k$ are left-bounded, right-unbounded read/write **work tapes**, initially blank with their heads at the leftmost cell.
- The nondeterministic transition function extends the single-tape definition to $\delta : Q \times \Gamma^{1+k} \to \mathcal P(Q \times \Gamma^k \times \{L, R, N\}^{1+k})$: given the current state and the $1 + k$ scanned symbols, each transition chooses a next state, symbols to write on the $k$ work tapes (leaving the input tape unchanged), and head movements in $\{L, R, N\}$ for all $1 + k$ tapes, respecting the left tape boundaries and keeping the input head within $\vdash w \dashv$.
- A *configuration* records the control state $q \in Q$, the input-tape head position $p_0 \in \{0, \ldots, |w| + 1\}$, and for each work tape $1 \le j \le k$ its head position $p_j$ and finite non-blank contents. A configuration is existential or universal according to whether $q \in Q_\exists$ or $q \in Q_\forall$, and inductive acceptance is defined identically to [Alternating Turing machine and acceptance](alternating-turing-machine.md).

Let $\mathcal M$ be such a space-bounded alternating Turing machine and let $f : \mathbb N \to \mathbb R_{\ge 0}$ be a function. Space usage counts only cells visited on the $k$ work tapes (the read-only input tape is not counted).

- The machine $\mathcal M$ is *$f$-space bounded* if on every input word $w \in \Sigma^*$ and on every computation path in its computation tree, $\mathcal M$ halts while using at most $f(|w|)$ cells across its work tapes.
- The class $\mathrm{ASpace}(f(n))$ is the set of all languages $L \subseteq \Sigma^*$ for which there is an $O(f(n))$-space bounded alternating Turing machine deciding $L$ (halting on every computation path of every input and accepting exactly the words in $L$).

Alternating polynomial space is the union

$$
\mathrm{APSpace} = \bigcup_{d \ge 1} \mathrm{ASpace}(n^d).
$$

## Remarks

The source's claims beyond the statement above. For a two-tape space-bounded machine with one read-only input tape and one work tape, Krötzsch bounds the input-head position by $p_1 \le n$ and counts at most $|Q| \cdot n \cdot f(n) \cdot |\Gamma|^{f(n)} = 2^{O(f(n))}$ configurations on inputs of length $n$ whenever $f(n) \ge \log n$ (Lecture 9, slide 9). The source also defines $f$-time bounded alternating Turing machines and the time classes $\mathrm{ATime}(f(n))$, $\mathrm{APTime}$, $\mathrm{AExpTime}$ and $\mathrm{A2ExpTime}$, as well as $\mathrm{ALogSpace} = \mathrm{ASpace}(\log n)$ and $\mathrm{AExpSpace} = \bigcup_{d \ge 1} \mathrm{ASpace}(2^{n^d})$ (Lecture 16, Definitions 16.3(1) and 16.4(1), slides 11–12, and slide 13). The slides write $\mathbb R^+$ for the codomain of $f$ (Definitions 16.3–16.4, slides 11–12); this page writes $\mathbb R_{\ge 0}$.

## Depends on

- [Alternating Turing machine and acceptance](alternating-turing-machine.md)

## Proof depends on

None.

## Sources

- Markus Krötzsch, *Complexity Theory*, Lecture 16: Alternation, TU Dresden, lecture slides of 9 December 2019, <https://iccl.inf.tu-dresden.de/w/images/c/cb/CT2019-Lecture-16-print.pdf>: Definition 16.3(2) (slide 11), Definition 16.4(2) (slide 12) and the table of common alternating complexity classes (slide 13).
- Markus Krötzsch, *Complexity Theory*, Lecture 9: Space Complexity, TU Dresden, lecture slides of 12 November 2019, <https://iccl.inf.tu-dresden.de/w/images/1/10/CT2019-Lecture-09-print.pdf>: Theorem 9.5 note (slide 7, separate read-only input tape) and Number of Possible Configurations (slide 9, read-only input tape + work tape, input-head bound $p_1 \le n$, and configuration count).
- Markus Krötzsch, *Complexity Theory*, Lecture 2: Turing Machines and Languages, TU Dresden, lecture slides of 21 October 2019, <https://iccl.inf.tu-dresden.de/w/images/7/7a/CT2019-Lecture-02-print.pdf>: Definition 2.9 (slide 14, $k$-tape transition function).
