# Alternating Turing machines

Alternating Turing machines partition their control states into existential and universal states and define acceptance inductively over computation trees. Space-bounded alternating Turing machines use a dedicated read-only endmarked input tape and read/write work tapes to define the classes $\mathrm{ASpace}(f)$ and $\mathrm{APSpace}$, which connect to deterministic exponential time through $\mathrm{ASpace}(f) \subseteq \mathrm{DTime}(2^{O(f)})$ for $f(n) \ge \log n$, and in particular $\mathrm{APSpace} \subseteq \mathrm{ExpTime}$, and from there to multi-stack decidability.

- [Alternating Turing machine and acceptance](alternating-turing-machine.md)
- [Alternating space complexity classes ASpace and APSpace](alternating-space-classes.md)
- [Alternating space is contained in exponential deterministic time](aspace-subset-dtime-exp.md)
- [Deterministic Turing machine decidability implies multi-stack decidability](dtm-decidable-implies-tm2-decidable.md)

## Sources

- Markus Krötzsch, *Complexity Theory*, Lecture 16: Alternation, TU Dresden, lecture slides of 9 December 2019, <https://iccl.inf.tu-dresden.de/w/images/c/cb/CT2019-Lecture-16-print.pdf>: Definitions 16.1–16.4 (slides 6, 7, 11, 12), common alternating complexity classes (slide 13), Theorem 16.9 (slide 21) and Corollary 16.11 (slide 25).
- Markus Krötzsch, *Complexity Theory*, Lecture 9: Space Complexity, TU Dresden, lecture slides of 12 November 2019, <https://iccl.inf.tu-dresden.de/w/images/1/10/CT2019-Lecture-09-print.pdf>: Theorem 9.5 note (slide 7), Number of Possible Configurations (slide 9), Configuration Graphs (slide 10) and Theorem 9.7 (slides 8 and 11).
- Markus Krötzsch, *Complexity Theory*, Lecture 5: Time Complexity and Polynomial Time, TU Dresden, lecture slides of 29 October 2019, <https://iccl.inf.tu-dresden.de/w/images/a/a0/CT2019-Lecture-05-print.pdf>: Definitions 5.1(1), 5.3, 5.5(1), 5.7(1) and Notation 5.6 (slides 4, 5, 7, 8) and the definition of $\mathrm{ExpTime}$ (slides 10–11).
- Markus Krötzsch, *Complexity Theory*, Lecture 3: Undecidability, TU Dresden, lecture slides of 22 October 2019, <https://iccl.inf.tu-dresden.de/w/images/0/0f/CT2019-Lecture-03-print.pdf>: Review and Definition 3.1 (slide 2).
- Markus Krötzsch, *Complexity Theory*, Lecture 2: Turing Machines and Languages, TU Dresden, lecture slides of 21 October 2019, <https://iccl.inf.tu-dresden.de/w/images/7/7a/CT2019-Lecture-02-print.pdf>: Definitions 2.2, 2.5 and 2.9 (slides 3, 7 and 14) and Variations of Turing-Machines (slide 12).
