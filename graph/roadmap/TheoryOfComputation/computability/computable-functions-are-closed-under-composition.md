# Computable functions are closed under composition

Let $A$, $B$ and $C$ be primitive recursively encodable types. If $g : A \to B$ and $f : B \to C$ are computable functions, then the composite $f \circ g : A \to C$ is computable.

Here each type has an encoding $e$ into $\mathbb N$ and a partial decoder $d$ with $d(e(x))=x$ for every element $x$. The function on $\mathbb N$ taking $n$ to $1+e(d(n))$ when $d(n)$ is defined and to $0$ otherwise must be primitive recursive. A function $h : X \to Y$ between such types is *computable* if the partial function on natural numbers that decodes the input in $X$, applies $h$ and encodes the output in $Y$ is partial recursive, with undefined value whenever decoding fails.
