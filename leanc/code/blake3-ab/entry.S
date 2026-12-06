// The blob's first bytes: Fast.run calls here with rdi = cpu words, rsi = mem bytes, rdx = ro bytes.
// The stack is aligned to 64 for the C code, whatever the caller's alignment; rbx, rbp, r12-r15 are kept (SysV).
        .intel_syntax noprefix
        .section .text.entry,"ax",@progbits
        .globl  b3_entry
b3_entry:
        push    rbp
        mov     rbp, rsp
        and     rsp, -64
        call    b3_driver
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
        mov     rax, rdi
        mov     r8, rdi
        mov     eax, esi
        mov     rcx, rdx
        rep stosb
        mov     rax, r8
        ret
        .section .note.GNU-stack,"",@progbits
