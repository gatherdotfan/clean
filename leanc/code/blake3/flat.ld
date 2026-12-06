/* One piece of code and read-only data, from address 0, entered at its first byte: see entry.S. */
ENTRY(blake3_entry)
SECTIONS
{
  . = 0;
  .text : { KEEP(*(.text.entry)) *(.text .text.*) *(.rodata .rodata.*) *(.data.rel.ro .data.rel.ro.*) }
  .data : { *(.data .data.*) *(.got) *(.got.plt) *(.bss .bss.*) *(COMMON) }
  /DISCARD/ : { *(.comment) *(.note .note.*) *(.eh_frame) *(.eh_frame_hdr) *(.llvm_addrsig) }
}
