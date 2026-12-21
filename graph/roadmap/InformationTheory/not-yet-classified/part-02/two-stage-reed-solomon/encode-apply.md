# Coordinates of the serial encoder

Given the two field node lists, a binary linear
regrouping $e:H≃F^k$, a binary inner map $g$ of length $l$, and outer message coefficients
$c_h$ for $h\lt K$, first form $z=\sum_h c_h x_i^h$. The output bit at $(i,j,b)$ equals bit $b$
of $g(\sum_h e(z)_h y_j^h)$. Thus the middle polynomial generally differs at each outer
position, whereas the binary map is fixed across both evaluation layers.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §10.5, Exercise 10.11, p. 197, specifies the kinds of constituent codes, not their individual output bits. Here the coordinate formula proves that outer evaluation precedes regrouping, middle evaluation and the common binary inner map.
