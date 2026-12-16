# Greedy codebook guarantee for maximum-likelihood decoding

For a channel $W$ with
a finite output alphabet and a finite set $C$ of distinct inputs, define its total success
$S(C)$ by summing
the largest likelihood $W(y\mid x)$ in $C$ at each output $y$, and set $S(\varnothing)=0$.
For equiprobable codewords this is code size times optimal success probability. Start with the
empty codebook and at each step add a word maximizing the new total success. After $k$ steps
its score is at least $(1-e^{-k/t})S(T)$ for every competing codebook $T$ of size $t>0$.
Adding an already chosen word is allowed in ties, including after all inputs have been used.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §18.7, Theorem 18.14 and its codebook application, pp. 367–368, for greedy insertion of new words and the factor $1-e^{-k/t}$. The version proved here compares with each finite competitor and permits repeated maximizing choices, without assuming a finite input alphabet. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
