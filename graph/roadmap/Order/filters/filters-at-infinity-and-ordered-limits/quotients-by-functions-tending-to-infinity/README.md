# Quotients by functions tending to infinity

Let $K$ be a field with a linear order that makes it a strictly ordered ring, and give $K$ its order topology. Let $F$ be a filter on a type $X$, let $f,g:X\to K$, and let $a\in K$. Suppose that $f(x)$ tends to $a$ along $F$, and that $g$ tends along $F$ to the upper-tail filter: for every threshold $b\in K$, the values $g(x)$ are eventually at least $b$ along $F$. Then the quotient $x\mapsto f(x)/g(x)$ tends to $0$ along $F$. Division by zero follows the convention $y/0=0$.

## Idea

The reciprocal $1/g(x)$ tends to zero along $F$, and the product of a function with a finite limit and a function tending to zero tends to zero.

## Statements

- [Quotients by functions tending to infinity (`Filter.Tendsto.div_atTop`)](quotients-by-functions-tending-to-infinity.md).
