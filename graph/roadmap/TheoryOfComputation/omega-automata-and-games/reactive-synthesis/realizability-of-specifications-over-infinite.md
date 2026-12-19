# Realizability of specifications over infinite words

Let $I$ and $O$ be finite sets of input and output propositions and $\Phi \subseteq (2^I \times 2^O)^\omega$ a specification. A *strategy* is a function $f : (2^I)^+ \to 2^O$; its outcome on an input word $x_0 x_1 \cdots$ is $(x_0, f(x_0))(x_1, f(x_0 x_1)) \cdots$. $\Phi$ is *realizable* if some strategy has all its outcomes in $\Phi$, and *finite-state realizable* if some strategy computed by a finite-state Mealy transducer does. In a common variant the output at each step may depend only on the earlier inputs, so that a strategy is a function $(2^I)^* \to 2^O$.

## Sources

- A. Pnueli and R. Rosner, "On the synthesis of a reactive module", *Proceedings of the 16th ACM POPL*, 1989
- R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1) designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, Sections 2.3 and 2.3.1 (designs as Mealy machines reading the current input; realizability), <https://www.cse.chalmers.se/~piterman/publications/2012/BJPPS12.pdf>
- E. Filiot, N. Jin and J.-F. Raskin, "An Antichain Algorithm for LTL Realizability", *Computer Aided Verification* (CAV 2009), LNCS 5643, pp. 263–277, Section 2 (the earlier-input variant, where each output is chosen before the corresponding input), <https://inria.hal.science/inria-00489952/document>
- W. Thomas, "Church's problem and a tour through automata theory", in *Pillars of Computer Science*, LNCS 4800, Springer, 2008
