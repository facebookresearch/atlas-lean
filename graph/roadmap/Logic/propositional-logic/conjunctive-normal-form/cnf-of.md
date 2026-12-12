# CNF of a proposition at a polarity

Let $\iota$ number the atoms by natural numbers. For a
polarity $p$ and a proposition $\varphi$, the CNF of $\varphi$ at polarity $p$ is the result of the
accumulating CNF builder at polarity $p$ on $\varphi$ with the empty CNF as accumulator; the atom
$a$ becomes the variable $\iota(a)$. Here $\varphi$ is built from atoms with $\wedge$, $\vee$ and
$\to$, and $\iota$ need not be injective.

## Remarks

An assignment $\sigma$ satisfies it exactly when $\varphi$ has truth value $p$ under
$\sigma \circ \iota$, so it is a CNF of $\varphi$ when $p$ is true and of the Boolean complement of
$\varphi$ when $p$ is false.
