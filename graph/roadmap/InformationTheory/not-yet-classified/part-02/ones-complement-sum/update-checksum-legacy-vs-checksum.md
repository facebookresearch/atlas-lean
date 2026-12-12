# Update Checksum Legacy vs checksum

For lists of 16-bit words, the legacy RFC 1141 update agrees with a nonzero recomputed checksum. If recomputation
gives positive zero, the update gives negative zero except when the old checksum and old word are zero and the new word is `65535`.
