# Partial derivatives and the Brzozowski derivative have the same language

For a regular
expression $r$ over an alphabet with decidable equality and a letter $a$, the union of the
languages of the partial derivatives of $r$ with respect to $a$ is the language of the Brzozowski
derivative $\partial_a r$ of $r$ with respect to $a$:
$\bigcup_{s \in \mathrm{pder}_a r} L(s) = L(\partial_a r)$.

## Sources

- T. Nipkow and D. Traytel, "Unified decision procedures for regular expression equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558, Springer, 2014, Sections 4.1 and 4.2 (the characteristic properties of derivatives and of partial derivatives, which this combines).
