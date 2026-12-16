# Uniform conditional gain for two identical binary laws

Fix $τ>0$. There is a $θ>0$,
independent of the finite side alphabet and of the probability law, with the following
property. Draw $(A,U)$ and $(B,V)$ independently from the same law, where $U,V$ are bits.
If $τ≤H(U\mid A)≤1-τ$, then $H(U\mid A)+θ≤H(U\mathbin{\mathrm{xor}}V\mid A,B)$.
Here both conditional entropies are in bits and null conditioning events require no
support assumption.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.5, Lemma 16.5.11(1), pp. 331–334 (finite side information, with closed bounds on the input entropy).
