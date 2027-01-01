# Polynomial-time maps have circuits generated in polynomial time

Let $\alpha$ and $\beta$ be types with canonical [bitstring encodings](../../../../complexity-classes/the-classes-p-np-and-conp/bitstring-encoding.md), both written $e$. The encodings used here are these: a Boolean is one bit; a natural number is written in binary, least significant bit first, with $0$ as the empty string; a pair $(a,b)$ is the [self-delimiting form](../../../../complexity-classes/the-classes-p-np-and-conp/delimit.md) of $e(a)$ followed by $e(b)$; a list, bitstrings included, is the concatenation of the self-delimiting forms of the encodings of its entries. Call a map $h:\alpha\to\beta$ *raw polynomial-time* when there is a [polynomial-time computable](../../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md) map $F$ from bitstrings to bitstrings with $F(e(a))=e(h(a))$ for every $a\in\alpha$. No particular output is required of $F$ on bitstrings that are not encodings.

Let $g$ be a raw polynomial-time map that sends each pair $(a,x)$, with $a\in\alpha$ and $x$ a bitstring, to a bitstring, and let $p$ and $r$ be raw polynomial-time maps from $\alpha$ to bitstrings. Then there is a raw polynomial-time map $C$ that sends each $a\in\alpha$ to a finite list of [gates](gate-value.md), each a triple of natural numbers, with the following property. For every $a\in\alpha$ and every bitstring $x$ such that $|x|=|p(a)|$ and $|g(a,x)|=|r(a)|$, the list of values obtained by [evaluating](eval-circuit.md) $C(a)$ on the assignment $x$ ends with $g(a,x)$: its last $|r(a)|$ entries are the bits of $g(a,x)$, in order.

The strings $p(a)$ and $r(a)$ enter only through their lengths, and $C(a)$ depends on $a$ but not on $x$. Nothing is claimed about an $x$ that fails one of the two length conditions, so the property is vacuous for an $a$ with no suitable $x$; it holds trivially when $r(a)$ is empty, since every list ends with the empty one.

## Sources

- derived here.
