# Even causal feedback cannot remove the ambiguity of an erased crossover report

A bit is flipped by independent noise of probabilities $p_0,p_1$. The receiver gets the
flipped bit and the noise report, which is erased with probability $e$. For $k+1$ uniform
messages, every fixed-length randomized code has average error at least
$k(2e\min(p_0,p_1))^n/(k+1)$. At each step the encoder may condition its next decision on
its own input and the output just received. A finite shared random seed is allowed. For
positive $k,e,p_0,p_1$ the error is strictly positive, regardless of block length.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part IV, Exercise IV.35(b,c), p. 471, asks for the zero-error capacities without and with feedback. The finite-length lower bound for randomized causal strategies is proved here; no variable-length termination convention is assumed. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
