# P is contained in BPP

Every decision problem decidable in deterministic polynomial time belongs to bounded-error probabilistic polynomial time:
$\mathsf{P} \subseteq \mathsf{BPP}$.

## Proof outline

Let $L \in \mathsf{P}$, witnessed by a deterministic polynomial-time decider $D$. In the random-string definition of BPP, take the constant-zero randomness polynomial and define the verifier on pairs of bitstrings by $R(x,r)=D(x)$. This is the composite of $D$ with the first projection $(x,r)\mapsto x$, so it is polynomial-time computable. It returns the correct answer for the only random string with probability $1$, which satisfies the BPP error bounds.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009; read in the authors' web draft of 2007-01-08, <https://theory.cs.princeton.edu/complexity/book.pdf>, whose Chapter 7, Section 7.1 numbering is used: Definition 7.4 (the random-string definition of BPP) and the paragraph after Remark 7.3 (a deterministic Turing machine is a special case of a probabilistic one, so BPP contains P).
