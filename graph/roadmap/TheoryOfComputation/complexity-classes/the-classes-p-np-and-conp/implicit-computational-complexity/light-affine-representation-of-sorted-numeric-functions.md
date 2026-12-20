# Light affine representation of a numeric function with normal and safe arguments

The binary numeral type in light affine logic is

$$
\mathrm{BINT}=\forall \alpha.\; !(\alpha\multimap\alpha)\multimap !(\alpha\multimap\alpha)\multimap §(\alpha\multimap\alpha).
$$

The numeral $\bar a$ for $a\in\mathbb N$ iterates its two supplied endomorphisms according to its binary digits, from most significant to least significant; the least significant digit gives the outermost application. Zero is the empty word and gives the identity endomorphism. For $k\ge 0$, write $c_k:\mathrm{BINT}\multimap §^k\mathrm{BINT}$ for the numeral-preserving coercion, with $c_0$ the identity.

For $m,n,k\ge 0$, consider a derivable judgment with inputs $x_1,\ldots,x_m:\mathrm{BINT}$ and $y_1,\ldots,y_n:§^k\mathrm{BINT}$, and result $t:§^k\mathrm{BINT}$. When $k\ge 1$ the $x_i$ are **normal** and the $y_j$ **safe**; when $k=0$ **all** variables are safe. The term represents $f:\mathbb N^m\times\mathbb N^n\to\mathbb N$ when, for every input $(\vec a,\vec b)$ and every $v\in\mathbb N$, substituting $\bar a_i$ and $c_k\bar b_j$ into $t$ gives a term equal in the logic to $c_k\bar v$ if and only if $f(\vec a:\vec b)=v$.

## Depends on

- [Typing in second-order light affine logic](light-affine-typing.md)

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Section 2, binary numerals and coercions (p. 201), representation by a term in context (p. 202), and Definition 6 (p. 203).
