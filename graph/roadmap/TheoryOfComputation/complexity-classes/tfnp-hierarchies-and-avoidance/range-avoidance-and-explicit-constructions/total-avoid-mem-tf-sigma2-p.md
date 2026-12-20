# Avoid belongs to TFΣ₂P

On the gate-list encoding with the fixed one-bit answer for
invalid instances, every input has a polynomially short answer. For some common polynomial
$p$ bounding the length of such an answer, validity of any candidate $y$ on input $x$ is
equivalent to acceptance by a polynomial-time test on $(x,y,z)$ for every $z$ of length
$p(|x|)$.

## Sources

- [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2, Observation 1, p. 8)](<https://arxiv.org/abs/2106.00875v3>), with the encoding conventions of `totalAvoid`.
