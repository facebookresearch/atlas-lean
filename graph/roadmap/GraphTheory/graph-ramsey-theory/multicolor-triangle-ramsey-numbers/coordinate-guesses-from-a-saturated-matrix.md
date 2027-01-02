# Coordinate guesses from a saturated matrix

OpenAI's unrefereed formal development defines this construction as follows. Let $H>0$, let $m\le s$ be natural numbers, and let $A:[s]\times[H]^m\to[H]$ be saturated. For a target word $y\in[H]^s$, its exceptional columns are

$$
E_y=\{z\in[H]^m:\ A(r,z)\ne y_r\text{ for every }r\in[s]\}.
$$

The construction indexes those columns by the injection $\iota_y:E_y\hookrightarrow[m]$ obtained by enumerating those columns and including their indices in $[m]$. Regard $[m]$ as the first $m$ coordinates of $[s]$. The forward guess $f(y)$ writes $z_{\iota_y(z)}$ in coordinate $\iota_y(z)$ for each $z\in E_y$ and writes $0$ in every other coordinate. The backward guess $g(x)$ reads the prefix $z=(x_0,\ldots,x_{m-1})$ of $x$ and returns the entire column: $g(x)_r=A(r,z)$.

## Depends on

- [Alphabet matrix saturation](alphabet-matrix-saturation.md)

## Sources

- OpenAI's ten-proofs formal development at revision 94bc0feb, unrefereed.
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
