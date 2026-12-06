/* One piece of code and read-only data, from address 0, entered at its first byte: see shim.c. */
ENTRY(zstd_entry)
SECTIONS
{
  . = 0;
  .text : { *(.text.entry) *(.text .text.*) *(.rodata .rodata.*) *(.data.rel.ro .data.rel.ro.*) }
  .data : { *(.data .data.*) *(.got) *(.got.plt) *(.bss .bss.*) *(COMMON) }
  /DISCARD/ : { *(.comment) *(.note .note.*) *(.eh_frame) *(.eh_frame_hdr) *(.llvm_addrsig) }
}
