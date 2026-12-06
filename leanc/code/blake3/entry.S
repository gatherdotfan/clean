// The code's first bytes. `Fast.run` calls here (System V: rdi = its words, rsi = its bytes, rdx = the
// read-only bytes, rbx, rbp and r12-r15 kept); glue.c's lattices does the work, on a stack aligned to 64,
// whatever the caller's alignment. Then memcpy and memset, for the copies whose size is not known when
// compiled (there is no C library).
        .intel_syntax noprefix
        .section .text.entry,"ax",@progbits
        .globl  blake3_entry
blake3_entry:
        push    rbp
        mov     rbp, rsp
        and     rsp, -64
        call    lattices
        mov     rsp, rbp
        pop     rbp
        vzeroupper
        ret

        .text
        .globl  memcpy
memcpy:
        mov     rax, rdi
        mov     rcx, rdx
        rep movsb
        ret

        .globl  memset
memset:
        mov     r8, rdi
        mov     eax, esi
        mov     rcx, rdx
        rep stosb
        mov     rax, r8
        ret
        .section .note.GNU-stack,"",@progbits
