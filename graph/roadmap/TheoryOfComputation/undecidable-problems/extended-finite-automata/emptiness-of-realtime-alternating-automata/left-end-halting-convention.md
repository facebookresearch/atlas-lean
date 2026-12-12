# A Turing machine that halts on its first return to the left end

The blank-input machine used in the unary simulation is a deterministic
single-tape Turing machine. Its tape has cells $0,1,2,\ldots$. The head starts
at cell $0$, which contains a distinguished symbol $\triangleright$ that the
machine never overwrites. There is no input word on the tape.

The machine has a unique halting state $q_f$. After leaving cell $0$, the head
returns there for the first time exactly when the machine halts: on a halting
run the return is the final step, and on a nonhalting run there is no return.
Thus the cell to inspect for halting is always cell $0$, and its content at
that step is the pair $(q_f,\triangleright)$ of state and scanned symbol.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, “Alternating, private alternating, and quantum alternating realtime automata,” *Logical Methods in Computer Science* 15(3):22 (2019), proof of Theorem 2.1, p. 22:4, paragraphs on the left end-marker and the initial state of the simulation ([published article](<https://doi.org/10.23638/LMCS-15(3:22)2019>); [arXiv:1407.0334v5](https://arxiv.org/abs/1407.0334v5)).
