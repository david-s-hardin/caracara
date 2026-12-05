;; Copyright (C) 2022-2026 David S. Hardin
;;
;; License: (An MIT/X11-style license)
;;
;;   Permission is hereby granted, free of charge, to any person obtaining a
;;   copy of this software and associated documentation files (the "Software"),
;;   to deal in the Software without restriction, including without limitation
;;   the rights to use, copy, modify, merge, publish, distribute, sublicense,
;;   and/or sell copies of the Software, and to permit persons to whom the
;;   Software is furnished to do so, subject to the following conditions:
;;
;;   The above copyright notice and this permission notice shall be included in
;;   all copies or substantial portions of the Software.
;;
;;   THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
;;   IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
;;   FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
;;   AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
;;   LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
;;   FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
;;   DEALINGS IN THE SOFTWARE.

(in-package "RTL")

(include-book "rtl/rel11/lib/rac" :dir :system)

(include-book "std/lists/update-nth" :dir :system)

(include-book "data-structures/list-defthms" :dir :system)

;;(include-book "data-structures/alist-defthms" :dir :system)

(include-book "data-structures/no-duplicates" :dir :system)

(include-book "rtl/rel11/lib/bits" :dir :system)

(include-book "arithmetic-5/top" :dir :system)

(include-book "nthcdr-thms")

(include-book "take-thms")

(SET-IGNORE-OK T)

;; Unfortunately, conflicts exist between arithmetic-5 and RTL that can 
;; severely slow down some proofs.  Much of this can be avoided by
;; disabling the following lemmas:

(in-theory
 #!acl2(disable |(mod (+ x y) z) where (<= 0 z)| |(mod (+ x (- (mod a b))) y)|
                |(mod (mod x y) z)| |(mod (+ x (mod a b)) y)| mod-cancel-*-const
                cancel-mod-+ reduce-additive-constant-< ash-to-floor |(floor x 2)|
                |(equal x (if a b c))| |(equal (if a b c) x)| |(logior 1 x)|
                mod-theorem-one-b |(mod (- x) y)| simplify-products-gather-exponents-<))

;; From accumulated-persistence

(in-theory
 #!acl2(disable SIMPLIFY-PRODUCTS-GATHER-EXPONENTS-EQUAL PREFER-POSITIVE-ADDENDS-EQUAL SIMPLIFY-SUMS-EQUAL
                |(equal (/ x) (/ y))| REDUCE-MULTIPLICATIVE-CONSTANT-EQUAL |(equal c (/ x))|
                |(equal (- x) (- y))| EQUAL-OF-PREDICATES-REWRITE |(equal c (- x))| |(equal (- x) c)|
                SIMPLIFY-TERMS-SUCH-AS-AX+BX-=-0 THE-FLOOR-BELOW THE-FLOOR-ABOVE DEFAULT-CAR DEFAULT-CDR
                |(< c (/ x)) positive c --- present in goal| |(< c (- x))| SIMPLIFY-SUMS-<
                |(< (/ x) c) positive c --- present in goal| REDUCE-RATIONAL-MULTIPLICATIVE-CONSTANT-<
                ACL2::REDUCE-MULTIPLICATIVE-CONSTANT-< |(< c (/ x)) positive c --- obj t or nil|
                |(< c (/ x)) negative c --- present in goal| |(< c (/ x)) negative c --- obj t or nil|
                |(< (/ x) c) positive c --- obj t or nil| |(< (/ x) c) negative c --- present in goal|
                |(< (/ x) c) negative c --- obj t or nil| |(< (/ x) (/ y))| |(< (- x) (- y))|
                INTEGERP-<-CONSTANT CONSTANT-<-INTEGERP |(< (- x) c)| REDUCE-INTEGERP-+ REDUCE-RATIONALP-+
                INTEGERP-MINUS-X META-INTEGERP-CORRECT RATIONALP-MINUS-X META-RATIONALP-CORRECT
                REDUCE-ADDITIVE-CONSTANT-EQUAL DEFAULT-PLUS-2 |(< (* x y) 0)| |(< (/ x) 0)|
                SIMPLIFY-TERMS-SUCH-AS-AX+BX-<-0-RATIONAL-COMMON REDUCE-RATIONALP-* DEFAULT-PLUS-1
                NORMALIZE-TERMS-SUCH-AS-A/A+B-+-B/A+B NTHCDR-WITH-LARGE-INDEX |(< x (+ c/d y))|
                |(equal (/ x) c)| PREFER-POSITIVE-ADDENDS-< REMOVE-STRICT-INEQUALITIES
                SIMPLIFY-TERMS-SUCH-AS-AX+BX-<-0-RATIONAL-REMAINDER |(< (+ c/d x) y)| |(< 0 (/ x))|))

(in-theory (disable si))


(defthmd integerp-forward-to-rationalp--thm
  (implies (integerp x)
           (rationalp x))
  :rule-classes ((:forward-chaining :trigger-terms ((integerp x))) :rewrite))

(defthmd integerp-forward-to-acl2-numberp--thm
  (implies (integerp x)
           (acl2-numberp x))
  :rule-classes ((:forward-chaining :trigger-terms ((integerp x))) :rewrite))


(DEFTHM BITS-UPPER-BOUND-LE
  (IMPLIES
   (AND (INTEGERP I) (INTEGERP J)
        (>= I J))
   (<= (BITS X I J) (1- (EXPT 2 (1+ (- I J))))))
 :INSTRUCTIONS
 (:PROMOTE (:CLAIM (INTEGERP (EXPT 2 (1+ (- I J)))))
           (:CLAIM (< (BITS X I J) (EXPT 2 (1+ (- I J))))
                   :HINTS (("Goal" :USE (:INSTANCE BITS-UPPER-BOUND))))
           :BASH)
  :rule-classes ((:forward-chaining :trigger-terms ((BITS X I J))) :rewrite))

(DEFTHM BITS-ELIM--THM
  (IMPLIES
   (AND (INTEGERP X)
        (INTEGERP I)
        (<= 0 X)
        (< X (EXPT 2 (1+ I))))
   (EQUAL (BITS X I 0) X))
  :hints (("Goal" :in-theory (e/d (bits-mod) ()))))

(defthm unsigned-byte-p-n-bits-elim--thm
  (implies
   (and (integerp n)
        (< 0 n)
        (unsigned-byte-p n val))
   (= (bits val (1- n) 0) val)))

(defthmd eq-si-eq--thm
  (implies (= x y)
           (= (si x r) (si y r))))

(defthm si-ne-ne--thm
  (implies (not (= (si x r) (si y r)))
           (not (= x y))))

(DEFTHM SI-NE-0--THM
  (IMPLIES (NOT (= (SI X R) 0))
           (NOT (= X 0)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (OR (= (SI X R) (SI 0 R)) (NOT (= X 0))))
  (:CONTRAPOSE 2)
  (:DIVE 1 1 2)
  (:REWRITE SI)
  :S :UP :UP (:DIVE 2 2) (:= 0)
  :UP :UP (:= (NOT (= X '0)))
  :TOP (:CONTRAPOSE 2) :BASH))

(defthm si-acl2-numberp--thm
  (implies
   (and (integerp x)
        (natp r))
   (acl2-numberp (si x r))))


(defthm si-integerp--thm
  (implies
   (and (integerp x)
        (natp r))
   (integerp (si x r))))


(DEFTHM UNSIGNED-BYTE-P-N-BITS-SI-ELIM--THM
  (IMPLIES
   (AND (INTEGERP N)
        (< 0 N)
        (UNSIGNED-BYTE-P N VAL))
   (= (BITS (SI VAL N) (1- N) 0) VAL))
 :INSTRUCTIONS
  (:PROMOTE
   (:DIVE 1)
   (:CLAIM (< (+ -1 N) N))
   (:REWRITE BITS-SI)
   (:REWRITE UNSIGNED-BYTE-P-N-BITS-ELIM--THM)
   :TOP :BASH))

(defthm unsigned-byte-p-32-bits-si-elim--thm
  (implies (unsigned-byte-p 32 val)
           (= (bits (si val 32) 31 0) val))
  :hints (("Goal" :use (:instance unsigned-byte-p-n-bits-si-elim--thm (n 32)))))

(defthm unsigned-byte-p-64-bits-si-elim--thm
  (implies (unsigned-byte-p 64 val)
           (= (bits (si val 64) 63 0) val))
  :hints (("Goal" :use (:instance unsigned-byte-p-n-bits-si-elim--thm (n 64)))))


(defthm arcdp-true-listp--thm
  (implies (arcdp lst)
           (true-listp lst))
  :rule-classes ((:forward-chaining :trigger-terms ((arcdp lst))) :rewrite))

;; From rtl/rel11/support/rac.lisp

(defthm as-aux-is-bounded
  (implies
   (and (arcdp r)
        (as-aux a v r)
        (acl2::<< e a)
        (acl2::<< e (caar r)))
   (acl2::<< e (caar (as-aux a v r)))))

(defthm as-aux-preserves-arcdp--thm
  (implies (arcdp r)
           (arcdp (as-aux a v r))))

;; Miscellany

(defthm car-append-consp--thm
  (implies (consp x)
           (= (car (append x y)) (car x))))


;; Other records lemmas

(defthm acl2-numberp-<<-non-acl2-numberp--thm
  (implies
   (and (acl2-numberp x)
        (not (acl2-numberp y)))
   (acl2::<< x y))
:hints (("Goal" :in-theory (e/d (acl2::<< lexorder alphorder) ()))))


(defthmd not-aifrp-means-arcdp--thm
  (implies (not (aifrp x))
           (arcdp x)))


(defthmd arcdp-not-aifrp--thm
  (implies
   (and (arcdp x)
        (cdr x))
   (not (aifrp x))))


(defthmd arcdp-not-cdar-eq-aifrp-tag-not-aifrp--thm
  (implies
   (and (arcdp x)
        (not (equal (cdar x) (aifrp-tag))))
   (not (aifrp x))))

(defthmd arcdp-not-cdr-aifrp--thm
  (implies
   (and (not (cdr x))
        (car (car x))
        (atom (car (car x)))
        (= (cdr (car x)) (aifrp-tag))) ;; 'UNLIKELY-TO-EVER-OCCUR-IN-AN-EXECUTABLE-COUNTERPART))
   (aifrp x)))

(defthm acl2->arcd-arcd->acl2-of-arcdp--thm
  (implies (arcdp x)
           (equal (acl2->arcd (arcd->acl2 x)) x)))


(defthm acl2->arcd-yields-arcdp--thm
  (arcdp (acl2->arcd x)))


(defthmd arcdp-len-gt-0--thm
  (implies
   (and (arcdp r)
        (not (= (ag a r) (default-get-valu))))
   (< 0 (len r))))

(defthmd arcdp-len-gt-1--thm
  (implies
   (and (not (= (ag a r) (default-get-valu)))
        (not (= (ag b r) (default-get-valu)))
        (not (= a b)))
        (cdr r))
  :hints (("Goal" :in-theory (e/d (ag)))))

(defthmd arcdp-len-gt-2--thm
  (implies
   (and (not (= (ag a r) (default-get-valu)))
        (not (= (ag b r) (default-get-valu)))
        (not (= (ag c r) (default-get-valu)))
        (not (= a b)) (not (= a c)) (not (= b c)))
   (cdr (cdr r)))
  :hints (("Goal" :in-theory (e/d (ag)))))


(defthmd arcdp-len-gt-3--thm
  (implies
   (and (not (= (ag a r) (default-get-valu)))
        (not (= (ag b r) (default-get-valu)))
        (not (= (ag c r) (default-get-valu)))
        (not (= (ag d r) (default-get-valu)))
        (not (= a b)) (not (= a c)) (not (= a d)) (not (= b c)) (not (= b d)) (not (= c d)))
   (cdr (cdr (cdr r))))
  :hints (("Goal" :in-theory (e/d (ag)))))


(defthm arcdp-ag-ne-0-len-gt-1--thm
  (implies
   (and (arcdp lst)
        (cdr lst)
        (< k (len lst)))
   (not (= (ag (car (nth k lst)) lst) 0)))
  :hints (("Goal" :in-theory (e/d (ag) ()))))

(defthm arcdp-ag-ne-0-len-eq-1--thm
  (implies
   (and (arcdp lst)
        (not (cdr lst))
        (<= 0 k) (< k (len lst))
        (not (equal (cdr (car lst)) (aifrp-tag))))
   (not (= (ag (car (nth k lst)) lst) 0)))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


(defthm arcdp-ag-ne-0--thm
  (implies
   (and (arcdp lst)
        (integerp k) (<= 0 k) (< k (len lst))
        (not (equal (cdr (car lst)) (aifrp-tag))))
   (not (= (ag (car (nth k lst)) lst) 0)))
  :hints (("Goal" :cases ((not (cdr lst)) (cdr lst)))
          ("Subgoal 2" :use (:instance ARCDP-AG-NE-0-LEN-EQ-1--THM))
          ("Subgoal 1" :use (:instance ARCDP-AG-NE-0-LEN-GT-1--THM))))


(defthmd ag-i-ne-ag-j-means-i-ne-j--thm
 (implies
  (and (arcdp lst)
       (not (= (ag i lst) (ag j lst))))
  (not (= i j)))
:hints (("Goal" :in-theory (e/d (ag) ()))))


;; 2022-01-24  Very useful result

(DEFTHM ARCDP-AG-KEY-EQ-DEFAULT-GET-VALU-NE-CAR-NTH--THM
  (IMPLIES
   (AND (ARCDP LST)
        (INTEGERP K)
        (<= 0 K)
        (< K (LEN LST))
        (NOT (EQUAL (CDR (CAR LST)) (AIFRP-TAG)))
        (= (AG KEY LST) (DEFAULT-GET-VALU)))
   (NOT (= (CAR (NTH K LST)) KEY)))
  :INSTRUCTIONS
  (:PROMOTE
   (:CLAIM (NOT (= (AG (CAR (NTH K LST)) LST) 0))
     :HINTS (("Goal" :USE (:INSTANCE ARCDP-AG-NE-0--THM))))
   (:PROVE :HINTS (("Goal" :USE (:INSTANCE AG-I-NE-AG-J-MEANS-I-NE-J--THM
                                            (I (CAR (NTH K LST)))
                                            (J KEY)))))))


(defthm arcdp-ag-car-car-eq-cdr-car--thm
  (implies
   (and (arcdp lst)
        (cdr lst))
   (= (ag (car (car lst)) lst) (cdr (car lst))))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


(defthm nth-of-cdr--thm
  (implies
   (and (integerp x)
        (<= 0 x))
   (= (nth x (cdr lst)) (nth (1+ x) lst))))


(defthm arcdp-cdr-nth-ne-0--thm
  (implies (arcdp lst)
           (not (= (cdr (nth k lst)) 0))))


(DEFTHM ARCDP-LEN-GT-1-AG-KEY-IS-CDR-OF-NTH-AUX1--THM
  (IMPLIES
   (AND (CONSP LST)
        (NOT (ZP K))
        (NOT (AIFRP (CAR (CADR LST))))
        (EQUAL 0 (CDR (NTH K LST)))
        (CONSP (CAR LST))
        (ARCDP (CDR LST))
        (NOT (EQUAL (CDR (CAR LST)) 0))
        (ACL2::<< (CAR (CAR LST)) (CAR (CADR LST)))
        (CDR LST)
        (< K (+ 1 (LEN (CDR LST)))))
   (NOT (EQUAL (CAR (NTH K LST))
               (CAR (CAR LST)))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (ARCDP LST))
  (:CLAIM (NOT (= (CDR (NTH K LST)) 0))
    :HINTS (("Goal" :USE (:INSTANCE ARCDP-CDR-NTH-NE-0--THM))))
  :BASH))


(DEFTHM ARCDP-LEN-GT-1-AG-KEY-IS-CDR-OF-NTH-AUX2--THM
 (IMPLIES
  (AND (CONSP LST)
       (NOT (ZP K))
       (NOT (EQUAL (CDR (CADR LST))
                   'UNLIKELY-TO-EVER-OCCUR-IN-AN-EXECUTABLE-COUNTERPART))
       (EQUAL 0 (CDR (NTH K LST)))
       (CONSP (CAR LST))
       (ARCDP (CDR LST))
       (NOT (EQUAL (CDR (CAR LST)) 0))
       (ACL2::<< (CAR (CAR LST)) (CAR (CADR LST)))
       (CDR LST)
       (< K (+ 1 (LEN (CDR LST)))))
  (NOT (EQUAL (CAR (NTH K LST)) (CAR (CAR LST)))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (ARCDP LST))
  (:CLAIM (NOT (= (CDR (NTH K LST)) 0))
          :HINTS (("Goal" :USE (:INSTANCE ARCDP-CDR-NTH-NE-0--THM))))
  :BASH))


(DEFTHM ARCDP-LEN-GT-1-AG-KEY-IS-CDR-OF-NTH-AUX3--THM
  (IMPLIES
    (AND (CONSP LST)
         (NOT (ZP K))
         (CDDR LST)
         (EQUAL 0 (CDR (NTH K LST)))
         (CONSP (CAR LST))
         (CONSP (CDR LST))
         (CONSP (CADR LST))
         (ARCDP (CDDR LST))
         (NOT (EQUAL (CDR (CADR LST)) 0))
         (ACL2::<< (CAR (CADR LST)) (CAR (CADDR LST)))
         (NOT (EQUAL (CDR (CAR LST)) 0))
         (ACL2::<< (CAR (CAR LST)) (CAR (CADR LST)))
         (CDR LST)
         (< K (+ 2 (LEN (CDDR LST)))))
    (NOT (EQUAL (CAR (NTH K LST))
                (CAR (CAR LST)))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (ARCDP LST))
  (:CLAIM (NOT (= (CDR (NTH K LST)) 0))
    :HINTS (("Goal" :USE (:INSTANCE ARCDP-CDR-NTH-NE-0--THM))))
  :BASH))


(defthm arcdp-len-gt-1-ag-key-is-cdr-of-nth--thm
  (implies
   (and (arcdp lst)
        (cdr lst)
        (integerp k) (<= 0 k) (< k (len lst)))
   (= (ag (car (nth k lst)) lst) (cdr (nth k lst))))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


(defthm arcdp-len-eq-1-ag-car-of-car-is-cdr-of-car--thm
  (implies
   (and (arcdp lst)
        (not (cdr lst))
        (consp (car lst))
        (not (equal (cdr (car lst)) (aifrp-tag))))
   (= (ag (car (car lst)) lst) (cdr (car lst))))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


;; dsh  Result I was looking for...

(defthm arcdp-ag-key-is-cdr-of-nth--thm
  (implies
   (and (arcdp lst)
        (not (equal (cdr (car lst)) (aifrp-tag)))
        (integerp k) (<= 0 k) (< k (len lst)))
   (= (ag (car (nth k lst)) lst) (cdr (nth k lst))))
  :hints (("Goal" :cases ((null lst) (not (cdr lst)) (cdr lst)))))


(defthm ag-aux-cdr--thm
  (implies
   (and (arcdp lst)
        (not (= k (car (car lst)))))
   (= (ag-aux k (cdr lst)) (ag-aux k lst))))


(defthmd ag-cdr--thm
  (implies
   (and (arcdp lst)
        (not (= k (car (car lst))))
        (not (= (cdr (car lst)) (aifrp-tag)))
        (not (= (cdr (cadr lst)) (aifrp-tag))))
   (= (ag k (cdr lst)) (ag k lst)))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


(DEFTHM ARCDP-AG-KEY-NE-0--THM
  (IMPLIES
   (AND (ARCDP LST)
        (NOT (EQUAL (CDR (CAR LST)) (AIFRP-TAG)))
        (INTEGERP k) (<= 0 k) (< k (LEN LST)))
   (NOT (= (AG (car (nth k lst)) LST) 0)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (= (AG (car (nth k lst)) LST)
                 (CDR (NTH K LST)))
     :HINTS (("Goal" :USE (:INSTANCE ARCDP-AG-KEY-IS-CDR-OF-NTH--THM))))
  (:DIVE 1 1)
  (:= (CDR (NTH K LST)))
  :TOP
  (:PROVE :HINTS (("Goal" :USE (:INSTANCE ARCDP-CDR-NTH-NE-0--THM))))))


(defthmd arcdp-ag-consp-cdr--thm
  (implies
   (and (arcdp lst)
        (consp (ag key (cdr lst))))
   (= (ag key (cdr lst)) (ag key lst)))
  :hints (("Goal" :in-theory (e/d (ag) ()))))

(defthm arcdp-ag-consp-nthcdr--thm
  (implies
   (and (arcdp lst)
        (consp (ag key (nthcdr i lst))))
   (= (ag key (nthcdr i lst)) (ag key lst)))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


(defthmd not-arcdp-cons-first-last--thm
  (implies
   (and (cdr lst)
        (not (arcdp (cons (car lst) (last lst)))))
   (not (arcdp lst))))


;; << theorems

(defthmd ag-a-r-last-r-<<-a-aux1--thm
  (IMPLIES
   (AND (ACL2::<< (CAR (CAR (LAST R))) A)
        (NOT (AIFRP R)))
   (EQUAL (AG-AUX A R) 0))
  :hints (("Goal" :in-theory (e/d (not-arcdp-cons-first-last--thm) ()))))


(defthmd ag-a-r-last-r-<<-a-aux2--thm
  (IMPLIES
   (AND (ARCDP A)
        (CONSP (CDR (CAR (LAST A)))))
   (NOT (AIFRP A))))

(defthmd ag-a-r-last-r-<<-a-aux3--thm
  (IMPLIES
   (AND (ACL2::<< (CAR (CAR (LAST R))) A)
        (NOT (AIFRP R)))
   (EQUAL (AG-AUX A R) 0))
  :hints (("Goal" :in-theory (e/d (not-arcdp-cons-first-last--thm) ()))))


(defthmd ag-a-r-last-r-<<-a--thm
  (implies
   (and (arcdp r)
        (not (atom (cdr (car (last r)))))
        (acl2::<< (caar (last r)) a))
   (equal (ag a r) (default-get-valu)))
  :hints (("Goal" :in-theory (e/d (ag ag-a-r-last-r-<<-a-aux1--thm
                                   ag-a-r-last-r-<<-a-aux2--thm ag-a-r-last-r-<<-a-aux3--thm) ())
                  :cases ((atom a) (consp a)))))


(defthmd ag-atom-a-r-last-r-<<-a--thm
  (implies
   (and (arcdp r)
        (atom a)
        (acl2::<< (caar (last r)) a))
   (equal (ag a r) (default-get-valu)))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


(defthmd ag-atom-a-r-a-<<-first-r--thm
  (implies
   (and (arcdp r)
        (atom a)
        (acl2::<< a (car (first r))))
   (equal (ag a r) (default-get-valu)))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


(defthmd <<-<=
  (implies
   (and (acl2::<< j k)
        (integerp i)
        (<= i j))
   (acl2::<< i k))
  :hints (("Goal" :in-theory (e/d (acl2::<< lexorder alphorder) ()))))


(defthmd <<-<=-upper
  (implies
   (and (acl2::<< i j)
        (integerp j)
        (<= j k))
   (acl2::<< i k))
  :hints (("Goal" :in-theory (e/d (acl2::<< lexorder alphorder) ()))))


(defthm <<-<
  (implies
   (and (acl2::<< j k)
        (integerp k))
   (< j k))
  :hints (("Goal" :in-theory (e/d (acl2::<< lexorder alphorder) ()))))


(defthm <<-<-rewrite
  (implies
   (and (integerp j)
        (integerp k))
        (= (acl2::<< j k)
   (< j k)))
  :hints (("Goal" :in-theory (e/d (acl2::<< lexorder alphorder) ()))))

(defthmd <-<<
  (implies
   (and (< j k)
        (integerp j)
        (integerp k))
   (acl2::<< j k)))

(defthm not-<<->=-rewrite
  (implies
   (and (integerp j)
        (integerp k))
        (= (not (acl2::<< j k))
   (>= j k)))
  :hints (("Goal" :in-theory (e/d (acl2::<< lexorder alphorder) ()))))


(defthmd <<-j-<=-j-minus-1
  (implies
   (and (acl2::<< j k)
        (integerp j)
        (integerp k))
   (<= j (+ -1 k)))
  :hints (("Goal" :in-theory (e/d (acl2::<< lexorder alphorder) ()))))


(defthm <<-integerp-nil--thm
  (implies (integerp x)
           (acl2::<< x nil))
  :hints (("Goal" :in-theory (e/d (acl2::<< lexorder alphorder) ()))))

(defthm <<-real/rationalp-nil--thm
  (implies (real/rationalp x)
           (acl2::<< x nil))
  :hints (("Goal" :in-theory (e/d (acl2::<< lexorder alphorder) ()))))

(defthm <<-complex/complex-rationalp-nil--thm
  (implies (characterp x)
           (acl2::<< x nil))
  :hints (("Goal" :in-theory (e/d (acl2::<< lexorder alphorder) ()))))

(defthm <<-characterp-nil--thm
  (implies (characterp x)
           (acl2::<< x nil))
  :hints (("Goal" :in-theory (e/d (acl2::<< lexorder alphorder) ()))))

(defthm <<-stringp-nil--thm
  (implies (stringp x)
           (acl2::<< x nil))
  :hints (("Goal" :in-theory (e/d (acl2::<< lexorder alphorder) ()))))


(defthm arcdp-car-car-<<-car-nth--thm
  (implies
   (and (arcdp lst)
        (integerp k)
        (< 0 k)
        (< k (len lst)))
   (acl2::<< (car (car lst)) (car (nth k lst)))))


(defthmd arcdp-car-nth-j-<<-car-nth-k-means-j-lt-k--thm
  (implies
   (and (arcdp lst)
        (integerp j)
        (< j (len lst))
        (acl2::<< (car (nth j lst)) (car (nth k lst))))
   (< j k)))


(defthm arcdp-car-car-<<-car-caddr-thm
  (implies
   (and (arcdp lst)
        (cddr lst))
   (acl2::<< (car (car lst)) (car (caddr lst))))
  :hints (("Goal" :use (:instance arcdp-car-car-<<-car-nth--thm (k 2)))))


;; Contrapose 5 to get the theorem you want :-)
(DEFTHM ARCDP-CAR-CAR-EQ-CAR-NTH-K-K-EQ-0--THM
  (IMPLIES
   (AND (ARCDP LST)
        (INTEGERP K)
        (< 0 K)
        (< K (LEN LST)))
   (NOT (= (CAR (CAR LST)) (CAR (NTH K LST)))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (ACL2::<< (CAR (CAR LST)) (CAR (NTH K LST))))
  :BASH))


(DEFTHM ARCDP-APPEND-TAKE-LE-LEN-NTHCDR--THM
  (IMPLIES
   (AND (ARCDP LST)
        (<= 0 J)
        (<= J (LEN LST)))
   (ARCDP (APPEND (TAKE J LST) (NTHCDR J LST))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (TRUE-LISTP LST))
  (:CLAIM (= (APPEND (TAKE J LST) (NTHCDR J LST)) LST)
    :HINTS (("Goal" :USE (:INSTANCE ACL2::APPEND-TAKE-NTHCDR--THM (I J)))))
  :BASH))


;; as-aux and as theorems

(defthm as-0-nil--thm
  (null (as key 0 nil))
  :hints (("Goal" :in-theory (e/d (as) ()))))


(defthm as-aux-consp--thm
  (implies (not (= v (default-get-valu)))
           (consp (as-aux a v r))))


(defthmd arcd->acl2-yields-arcdp--thm
  (implies
   (and (arcdp r)
        (cdr r))
   (arcdp (arcd->acl2 r))))

(defthmd arcd->acl2-yields-arcdp-when-cdar-ne-aifrp-tag--thm
  (implies
   (and (arcdp r)
        (not (= (cdar r) (aifrp-tag))))
   (arcdp (arcd->acl2 r))))


(defthmd as-preserves-arcdp-v-ne-default-get-valu--thm
  (implies
   (and (arcdp r)
        (cdr r)
        (not (= v (default-get-valu))))
   (arcdp (as a v r)))
  :hints (("Goal" :in-theory (e/d (as) ()))))


(defthmd as-preserves-arcdp-len-gt-2--thm
  (implies
   (and (arcdp r)
        (cdr (cdr r)))
    (arcdp (as a v r)))
  :hints (("Goal" :in-theory (e/d (as) ())
                  :induct (as-aux a v r))))


(defthm as-preserves-arcdp--thm
  (implies
   (and (arcdp r)
        (not (= (cdr (car r)) (aifrp-tag)))
        (not (= (cdr (cadr r)) (aifrp-tag)))
        (not (= v (aifrp-tag))))
   (arcdp (as a v r)))
  :hints (("Goal" :in-theory (e/d (as) ()))))


(defthm as-aux-default-get-valu-nil--thm
  (implies (= v (default-get-valu))
           (null (as-aux a v nil)))
  :hints (("Goal" :in-theory (e/d (as-aux) ()))))


(defthm as-default-get-valu-nil--thm
  (implies (= v (default-get-valu))
           (null (as a v nil)))
  :hints (("Goal" :in-theory (e/d (as) ()))))


(defthm as-aux-len--thm
  (implies (not (= v (default-get-valu)))
           (<= (len r) (len (as-aux a v r)))))


(defthm as-aux-default-get-valu-len--thm
  (implies (= v (default-get-valu))
           (<= (len (as-aux a v r)) (len r))))

(defthm as-aux-len-minus-1--thm
  (<= (1- (len r)) (len (as-aux a v r))))


(defthm as-aux-car-default-get-valu-is-cdr--thm
  (implies
   (and (arcdp lst)
        (= v (default-get-valu)))
   (= (as-aux (car (car lst)) v lst)
      (cdr lst)))
  :hints (("Goal" :in-theory (e/d (as-aux) ()))))


(defthm as-car-default-get-valu-not-cdr-is-null--thm
  (implies
   (and (arcdp lst)
        (not (cdr lst))
        (= v (default-get-valu))
        (not (= (cdr (car lst)) (aifrp-tag))))
   (null (as (car (car lst)) v lst)))
  :hints (("Goal" :in-theory (e/d (as) ()))))

(defthm as-car-default-get-valu-is-cdr--thm
  (implies
   (and (arcdp lst)
        (= v (default-get-valu))
        (not (= (cdr (car lst)) (aifrp-tag)))
        (not (= (cdr (cadr lst)) (aifrp-tag))))
   (= (as (car (car lst)) v lst)
      (cdr lst)))
  :hints (("Goal" :in-theory (e/d (as) ()))))


(defthm as-aux-take-le-len--thm
  (implies
   (and (arcdp lst)
        (integerp j)
        (< j (len lst))
        (acl2::<< (car (nth j lst)) key))
   (= (take (1+ j) (as-aux key v lst)) (take (1+ j) lst)))
  :hints (("Goal" :in-theory (e/d (as-aux) ()))))


(defthm as-aux-take--thm
  (implies
   (and (arcdp lst)
        (integerp j)
        (acl2-numberp key)
        (acl2::<< (car (nth j lst)) key))
   (= (take (1+ j) (as-aux key v lst)) (take (1+ j) lst)))
  :hints (("Goal" :cases ((< j (len lst)) (>= j (len lst))))))


(DEFTHMD AS-TAKE-LE-LEN-AUX1--THM
  (IMPLIES
   (AND (< 0 J)
        (CDR LST)
        (CONSP LST)
        (CONSP (CAR LST))
        (ARCDP (CDR LST))
        (NOT (EQUAL (CDR (CAR LST)) 0))
        (ACL2::<< (CAR (CAR LST))
                  (CAR (CADR LST)))
        (NOT (CONSP (CDR (CAR LST))))
        (INTEGERP J)
        (<= 0 J)
        (< J (+ 1 (LEN (CDR LST))))
        (ACL2-NUMBERP KEY)
        ;;(<= 0 KEY)
        (ACL2::<< (CAR (NTH J LST)) KEY)
        (NOT (EQUAL (CDR (CAR LST))
                    'UNLIKELY-TO-EVER-OCCUR-IN-AN-EXECUTABLE-COUNTERPART))
        (NOT (ACL2::<< KEY (CAR (CAR LST))))
        (NOT (EQUAL KEY (CAR (CAR LST)))))
   (EQUAL (TAKE J (AS-AUX KEY V (CDR LST)))
          (TAKE J (CDR LST))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (ARCDP LST))
  (:CLAIM (= (TAKE (1+ J) (AS-AUX KEY V LST))
             (TAKE (1+ J) LST))
    :HINTS (("Goal" :USE (:INSTANCE AS-AUX-TAKE--THM))))
  :BASH))

(defthm as-take-le-len--thm
  (implies
   (and (arcdp lst)
        (atom (cdr (car lst)))
        (integerp j)
        (<= 0 j)
        (< j (len lst))
        (acl2-numberp key)
        (acl2::<< (car (nth j lst)) key)
        (not (EQUAL (CDR (CAR LST)) (aifrp-tag))))
   (= (take (1+ j) (as key v lst)) (take (1+ j) lst)))
  :hints (("Goal" :in-theory (e/d (as as-take-le-len-aux1--thm) ())
                  :cases ((not (cdr lst)) (and (= j 0) (cdr lst)) (and (> j 0) (cdr lst))))))


(defthm as-take--thm
  (implies
   (and (arcdp lst)
        (atom (cdr (car lst)))
        (not (equal (cdr (car lst)) (aifrp-tag)))
        (integerp j)
        (<= 0 j)
        (acl2-numberp key)
        (acl2::<< (car (nth j lst)) key))
   (= (take (1+ j) (as key v lst)) (take (1+ j) lst)))
  :hints (("Goal" :cases ((< j (len lst)) (>= j (len lst))))))


(defthm as-nth--thm
  (implies
   (and (arcdp lst)
        (atom (cdr (car lst)))
        (not (equal (cdr (car lst)) (aifrp-tag)))
        (integerp j)
        (<= 0 j)
        (acl2-numberp key)
        (acl2::<< (car (nth j lst)) key))
   (= (nth j (as key v lst)) (nth j lst)))
  :hints (("Goal" :use (:instance acl2::take-eq-nth-eq--thm
                                   (n (+ 1 j))
                                   (x (as key v lst))
                                   (y lst)))))


(defthm as-car--thm
  (implies
   (and (arcdp lst)
        (atom (cdr (car lst)))
        (not (equal (cdr (car lst)) (aifrp-tag)))
        (acl2-numberp key)
        (acl2::<< (car (car lst)) key))
   (= (car (as key v lst)) (car lst)))
  :hints (("Goal" :use (:instance as-nth--thm (j 0)))))


(defthm arcdp-len-gt-1-as-car-nth-k-is-update-nth-k--thm
  (implies
   (and (arcdp lst)
        (not (= v (default-get-valu)))
        (cdr lst)
        (integerp k) (<= 0 k) (< k (len lst))
        (atom (car (nth k lst))))
   (= (as (car (nth k lst)) v lst) (update-nth k (cons (car (nth k lst)) v) lst)))
  :hints (("Goal" :in-theory (e/d (as) ()))))


(defthmd arcdp-len-gt-1-as-key-is-update-nth-k--thm
  (implies
   (and (arcdp lst)
        (not (= v (default-get-valu)))
        (cdr lst)
        (integerp k) (<= 0 k) (< k (len lst))
        (= (car (nth k lst)) key)
        (atom (car (nth k lst))))
   (= (as key v lst) (update-nth k (cons key v) lst)))
  :hints (("Goal" :in-theory (e/d (as) ()))))


(defthm arcdp-len-eq-1-as-j--thm
  (implies
   (and (arcdp lst)
        (not (= v (default-get-valu)))
        (not (cdr lst))
        (not (equal v (aifrp-tag)))
        (not (equal (cdr (car lst)) (aifrp-tag))))
   (= (as (car (car lst)) v lst) (list (cons (car (car lst)) v))))
  :hints (("Goal" :in-theory (e/d (as as-aux) ()))))


(defthm as-default-get-valu-len-le--thm
  (implies
   (and (arcdp lst)
        (= v (default-get-valu))
        (not (= (cdr (car lst)) (aifrp-tag)))
        (not (= (cdr (cadr lst)) (aifrp-tag))))
   (<= (len (as a v lst)) (len lst)))
  :hints (("Goal" :in-theory (e/d (as) ()))))


(defthm as-default-get-valu-len-ge--thm
  (implies
   (and (arcdp lst)
        (not (= (cdr (car lst)) (aifrp-tag)))
        (not (= (cdr (cadr lst)) (aifrp-tag))))
   (>= (len (as a v lst)) (1- (len lst))))
  :hints (("Goal" :in-theory (e/d (as) ()))))


(defthm as-len-not-default-get-valu-le--thm
  (implies
   (and (arcdp lst)
        (not (= v (default-get-valu)))
        (not (= v (aifrp-tag)))
        (not (= (cdr (car lst)) (aifrp-tag))))
   (<= (len lst) (len (as a v lst))))
  :hints (("Goal" :in-theory (e/d (as) ()))))


(defthm as-len-not-default-get-valu-ge--thm
  (implies
   (and (arcdp lst)
        (not (= v (default-get-valu)))
        (not (= v (aifrp-tag)))
        (not (= (cdr (car lst)) (aifrp-tag))))
   (>= (1+ (len lst)) (len (as a v lst))))
  :hints (("Goal" :in-theory (e/d (as) ()))))


(defthm arcdp-as-atom-lt-len--thm
  (implies
   (and (arcdp lst)
        (not (= v (default-get-valu)))
        (not (= v (aifrp-tag)))
        (atom j)
        (acl2::<< j (car (car lst))))
   (= (len (as j v lst)) (1+ (len lst))))
  :hints (("Goal" :in-theory (e/d (as as-aux) ()))))


;; Important for cdr/non-cdr reasoning???

(defthm arcdp-as-car-car-default-get-val-is-cdr--thm
  (implies
   (and (arcdp lst)
        (cddr lst))
   (= (as (car (car lst)) (default-get-valu) lst)
      (cdr lst)))
  :hints (("Goal" :in-theory (e/d (as as-aux ag ag-aux) ()))))


(defthm arcdp-as-k-is-update-nth-k--thm
  (implies
   (and (arcdp lst)
        (not (= v (default-get-valu)))
        (< k (len lst))
        (not (equal v (aifrp-tag)))
        (NOT (EQUAL (CDR (NTH K LST)) (aifrp-tag))))
   (= (as (car (nth k lst)) v lst) (update-nth k (cons (car (nth k lst)) v) lst)))
  :hints (("Goal" :in-theory (e/d (as) ()))))


(defun cars (lst)
  (cond ((endp lst) nil)
        (t (cons (car (car lst)) (cars (cdr lst))))))

(defun cdrs (lst)
  (cond ((endp lst) nil)
        (t (cons (cdr (car lst)) (cdrs (cdr lst))))))


(defun arcdp-cars (lst)
  (cond ((not (arcdp lst)) nil)
        ((null lst) nil)
        (t (cons (car (car lst)) (arcdp-cars (cdr lst))))))

(defun arcdp-cdrs (lst)
  (cond ((not (arcdp lst)) nil)
        ((null lst) nil)
        (t (cons (cdr (car lst)) (arcdp-cdrs (cdr lst))))))

(defthm arcdp-cdrs-len--thm
  (implies (arcdp lst)
           (= (len (arcdp-cdrs lst)) (len lst))))

(defthm arcdp-cdrs-nth--thm
  (implies (arcdp lst)
           (= (nth j (arcdp-cdrs lst)) (cdr (nth j lst)))))


(defthmd arcdp-cdr-car--thm
  (implies
   (arcdp lst)
   (= (car (arcdp-cdrs lst)) (cdr (car lst)))))


(defthm arcdp-<<-car-car-not-member-equal--thm
  (implies (acl2::<< a (car (car r)))
           (not (member-equal a (arcdp-cars r)))))


(defthmd nthcdr-arcdp-cdrs--thm
  (implies
   (arcdp lst)   
   (= (nthcdr j (arcdp-cdrs lst)) (arcdp-cdrs (nthcdr j lst)))))


;; This theorem must not precede nthcdr-arcdp-cdrs--thm
(defthm arcdp-nthcdr--thm
  (implies (arcdp x)
           (arcdp (nthcdr j x))))

(defthmd cdr-arcdp-cdrs-swap--thm
  (implies (arcdp lst)
           (= (cdr (arcdp-cdrs lst))
              (arcdp-cdrs (cdr lst)))))


;; vvvv half-rac-thms

(defthm as-ag-same--thm
  (implies (= (ag k r) n)
           (= (as k n r) r)))


;; AP
(defthmd one-ag-ne-default-consp--thm
  (implies
   (and (not (= (ag a r) (default-get-valu)))
        (not (= (ag a r) (aifrp-tag))))
   (consp r))
  :hints (("Goal" :in-theory (e/d (ag) ()))))

(defthm one-ag-ne-default-arcdp--thm
  (implies
   (and (not (= (ag a r) (default-get-valu)))
        (not (= (ag a r) (aifrp-tag))))
   (arcdp r))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


(defthmd nth-len-minus-1-eq-car-last--thm
  (implies (true-listp lst)
           (= (nth (1- (len lst)) lst) (car (last lst)))))


(DEFTHMD AG-ATOM-A-R-NTH-LEN-MINUS-1-R-<<-A--THM
  (IMPLIES
   (AND (ARCDP R)
        (ATOM A)
        (ACL2::<< (CAR (NTH (1- (LEN R)) R)) A))
   (EQUAL (AG A R) (DEFAULT-GET-VALU)))
 :INSTRUCTIONS
 (:PROMOTE
   (:CLAIM (= (NTH (1- (LEN R)) R) (CAR (LAST R)))
           :HINTS (("Goal" :USE (:INSTANCE NTH-LEN-MINUS-1-EQ-CAR-LAST--THM
                                            (LST R)))))
   (:PROVE :HINTS (("Goal" :USE (:INSTANCE AG-ATOM-A-R-LAST-R-<<-A--THM))))))

;; ^^^ half-rac-thms

(defthm ag-aux-ne-default-get-valu-means-member-equal-cons--thm
  (implies
   (and (arcdp r)
         (not (= (ag-aux a r) (default-get-valu))))
   (member-equal (cons a (ag-aux a r)) r)))


(defthm ag-ne-default-get-valu-means-member-equal-cons--thm
  (implies
   (and (arcdp r)
        (not (= (cdr (car r)) (aifrp-tag)))
        (not (= (ag a r) (default-get-valu))))
   (member-equal (cons a (ag a r)) r))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


(defthm ag-aux-ne-default-get-valu-means-member-equal-arcdp-cdrs--thm
  (implies
   (and (arcdp r)
        (not (= (ag-aux a r) (default-get-valu))))
   (member-equal (ag-aux a r) (arcdp-cdrs r))))


(defthm ag-aux-ne-default-get-valu-means-member-equal-arcdp-cars--thm
  (implies
   (and (arcdp r)
        (not (= (ag-aux a r) (default-get-valu))))
   (member-equal a (arcdp-cars r))))


(defthm ag-ne-default-get-valu-means-member-equal-arcdp-cdrs--thm
  (implies
   (and (arcdp r)
        (not (= (ag a r) (default-get-valu))))
   (member-equal (ag a r) (arcdp-cdrs r)))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


(defthm ag-ne-default-get-valu-means-member-equal-arcdp-cars--thm
  (implies
   (and (arcdp r)
        (not (= (cdr (car r)) (aifrp-tag)))
        (not (= (ag a r) (default-get-valu))))
   (member-equal a (arcdp-cars r)))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


(defthm member-equal-nth--thm
  (implies (member-equal x lst)
           (= (nth (- (len lst) (len (member-equal x lst))) lst) x)))


(defthmd ag-aux-nth--thm
  (implies
   (and (arcdp r)
        (member-equal a (arcdp-cars r)))
   (= (ag-aux a r)
      (cdr (nth (- (len (arcdp-cars r)) (len (member-equal a (arcdp-cars r)))) r)))))


(defthmd ag-nth--thm
  (implies
   (and (member-equal a (arcdp-cars r))
        (not (= (cdr (car r)) (aifrp-tag))))
   (= (ag a r)
      (cdr (nth (- (len (arcdp-cars r)) (len (member-equal a (arcdp-cars r)))) r))))
  :hints (("Goal" :in-theory (e/d (ag ag-aux-nth--thm) ()))))


(defun arcdp-gt (low lst)
  (cond ((endp lst) t)
        ((<= (ag (car (car lst)) lst) low) nil)
        (t (arcdp-gt low (cdr lst)))))

(defun arcdp-ne (v lst)
  (cond ((endp lst) t)
        ((= (ag (car (car lst)) lst) v) nil)
        (t (arcdp-ne v (cdr lst)))))


(defun cdrs-in-cars-unique-exceptfor (v cars cdrs)
  (cond
   ((endp cdrs) t)
   ((= (car cdrs) 0) nil)
   (t (and (or (= (car cdrs) v)
               (and (member-equal (car cdrs) cars)
                    (not (member-equal (car cdrs) (cdr cdrs)))))
           (cdrs-in-cars-unique-exceptfor v cars (cdr cdrs))))))

(defun cdrs-in-cars-exceptfor (v cars cdrs)
  (cond
   ((endp cdrs) t)
   (t (and (or (= (car cdrs) v)
               (member-equal (car cdrs) cars))
           (cdrs-in-cars-unique-exceptfor v cars (cdr cdrs))))))


(defun arcdp-ne-default-get-valu (lst)
  (cond
   ((endp lst) t)
   ((= (ag (car (car lst)) lst) (default-get-valu)) nil)
   (t (arcdp-ne-default-get-valu (cdr lst)))))


(defthmd arcdp-ne-default-get-valu-ag-ne--thm
  (implies
   (and (member-equal x (arcdp-cars lst))
        (arcdp-ne-default-get-valu lst))
   (not (= (ag x lst) (default-get-valu))))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


(defun arcdp-le (high lst)
  (cond ((endp lst) t)
        ((> (ag (car (car lst)) lst) high) nil)
        (t (arcdp-le high (cdr lst)))))


(defun no-self-loopsp (lst)
  (cond ((endp lst) t)
        ((not (= (ag (car (car lst)) lst) (car (car lst))))
         (no-self-loopsp (cdr lst)))
        (t nil)))


(defthm no-self-loopsp-ag-x-ne-x--thm
  (implies
   (and (not (= (ag x lst) (default-get-valu)))
        (not (= (ag x lst) (aifrp-tag)))
        (no-self-loopsp lst))
   (not (= (ag x lst) x)))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


(defthmd no-duplicatesp-equal-ag-aux-x-ne-ag-aux-y--thm
  (implies
   (and (arcdp lst)
        (not (= x y))
        (not (= (ag-aux y lst) (default-get-valu)))
        (no-duplicatesp-equal (arcdp-cdrs lst)))
   (not (= (ag-aux x lst) (ag-aux y lst)))))


;; Contrapose this

(defthmd no-duplicatesp-equal-ag-x-ne-ag-y--thm
  (implies
   (and (not (= x y))
        (not (= (ag y lst) (default-get-valu)))
        (no-duplicatesp-equal (arcdp-cdrs lst)))
   (not (= (ag x lst) (ag y lst))))
  :hints (("Goal" :in-theory (e/d (ag) ()))))


;; AP  2025-10-02
(in-theory (disable ACL2-NUMBERP-<<-NON-ACL2-NUMBERP--THM ARCDP-CDRS)) 
