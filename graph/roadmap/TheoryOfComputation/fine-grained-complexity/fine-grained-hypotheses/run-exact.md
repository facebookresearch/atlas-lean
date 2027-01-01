# Exact execution of a word-RAM program

For a finite list of instructions and an
initial state of any width and memory size, return the final state if the counter first leaves
the zero-based list after exactly $t$ successful instructions, and no result otherwise.
An initially out-of-range counter takes zero steps. A failed memory access is not a halt.
