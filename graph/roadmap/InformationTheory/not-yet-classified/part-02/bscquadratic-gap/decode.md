# Unique-ball decoding

For a binary length-$n$ encoding table with $M$ labels and natural
radius $e$, return the unique label within Hamming distance $e$ of the received word. Report
failure when there are no such labels or when more than one qualifies.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.3, p. 129. The exercise asks for a capacity-gap achievability bound. Here the chosen decoder returns a label only if it is the unique one in an integer-radius ball; that decoder convention is part of this proof.
