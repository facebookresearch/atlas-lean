# Coding of a ring by natural numbers

A coding of a commutative ring $A$ assigns to some
natural numbers $c$ (the codes) an element of $A$, so that every element of $A$ has at least one
code (so $A$ is countable), and equality, addition and multiplication are computable on codes:
there are partial recursive functions which, on codes $c$ and $d$ of $a$ and $b$, halt and return
whether $a = b$, a code of $a + b$ and a code of $a \cdot b$ respectively. Nothing is required of
them on numbers that are not codes. A natural number stands for the finite string over a finite
alphabet with that index in a fixed computable enumeration of all strings, so this is an encoding
of $A$ by finite strings. Codes need not be unique.
