# Integrating a characteristic function over a symmetric interval

Let $μ$ be a finite measure on the real line and $r>0$. Integrating its characteristic function $t↦\int e^{itx}\,dμ(x)$ from $-r$ to $r$ gives $2r\int \operatorname{sinc}(rx)\,dμ(x)$, regarded as a complex number. Here $i^2=-1$, and $\operatorname{sinc}(u)=\sin(u)/u$ for nonzero $u$ with value one at zero.

## Idea

For fixed $x$, the positive and negative frequency contributions cancel their imaginary parts. Averaging the remaining cosine over the interval produces the sinc factor.

## Statements

- [A symmetric integral of a characteristic function is a sinc average](a-symmetric-integral-of-a-characteristic-functio.md) (`MeasureTheory.integral_charFun_Icc`)
