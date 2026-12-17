# Successive cancellation source decompressor

After reconstructing the transformed bits,
apply the inverse transform. The message contains only the coordinates in $S$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.3.2, Algorithms 16.3.1–2, pp. 316–317, send selected coordinates and invert a matrix after successive decisions. Here the decoder uses the inverse of a supplied bijection and the prefix MAP rule for a general source PMF.
