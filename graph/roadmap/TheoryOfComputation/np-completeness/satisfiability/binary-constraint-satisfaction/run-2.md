# Correctness and time bound of the verifier machine

Start the machine at its start label
with $x$ on the input stack $X$, $w$ on the certificate stack $W$ and every other stack empty.
Within $1024(|x| + |w| + 1)^3$ steps it reaches `yes` if the check accepts $(x, w)$ and `no`
otherwise.
