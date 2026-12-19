# Alternating space complexity classes ASpace and APSpace

Let $\mathcal M$ be an [alternating Turing machine](alternating-turing-machine.md) over an input alphabet $\Sigma$, assumed, as usual, to have a separate input tape whose cells are not counted when measuring space complexity, and let $f : \mathbb N \to \mathbb R_{\ge 0}$ be a function.

- The machine $\mathcal M$ is *$f$-space bounded* if on every input word $w \in \Sigma^*$ and on every computation path in its computation tree, $\mathcal M$ halts while using at most $f(|w|)$ cells on its non-input tapes.
- The class $\mathrm{ASpace}(f(n))$ is the set of all languages $L \subseteq \Sigma^*$ for which there is an $O(f(n))$-space bounded alternating Turing machine deciding $L$ (halting on every computation path of every input and accepting exactly the words in $L$).

Alternating polynomial space is the union

$$
\mathrm{APSpace} = \bigcup_{d \ge 1} \mathrm{ASpace}(n^d).
$$

## Remarks

The source's claims beyond the statement above. The source also defines $f$-time bounded alternating Turing machines and the time classes $\mathrm{ATime}(f(n))$, $\mathrm{APTime}$, $\mathrm{AExpTime}$ and $\mathrm{A2ExpTime}$, as well as $\mathrm{ALogSpace} = \mathrm{ASpace}(\log n)$ and $\mathrm{AExpSpace} = \bigcup_{d \ge 1} \mathrm{ASpace}(2^{n^d})$ (Definitions 16.3(1) and 16.4(1), slides 11–12, and slide 13). The slides write $\mathbb R^+$ for the codomain of $f$ (Definitions 16.3–16.4, slides 11–12); this page writes $\mathbb R_{\ge 0}$.

## Depends on

- [Alternating Turing machine and acceptance](alternating-turing-machine.md)

## Proof depends on

None.

## Sources

- Markus Krötzsch, *Complexity Theory*, Lecture 16: Alternation, TU Dresden, lecture slides of 9 December 2019, <https://iccl.inf.tu-dresden.de/w/images/c/cb/CT2019-Lecture-16-print.pdf>: Definition 16.3(2) (slide 11), Definition 16.4(2) (slide 12) and the table of common alternating complexity classes (slide 13).
