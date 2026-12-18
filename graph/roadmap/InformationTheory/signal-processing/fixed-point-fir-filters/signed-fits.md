# Signed Fits

The integer $z$ lies between the signed code bounds `signedMinCode w` and `signedMaxCode w`,
that is $-2^{w-1} \le z \le 2^{w-1} - 1$, with $w - 1$ truncated at $0$. For $1 \le w$ these are
exactly the integers representable as a signed $w$-bit code. At $w = 0$ the same formula gives
$\{-1, 0\}$, of which only $0$ is representable.
