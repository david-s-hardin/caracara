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

(include-book "rac-thms")

(include-book "aset-trans")

(SET-IGNORE-OK T)

(in-theory
 #!acl2(disable |(mod (+ x y) z) where (<= 0 z)| |(mod (+ x (- (mod a b))) y)|
                |(mod (mod x y) z)| |(mod (+ x (mod a b)) y)| mod-cancel-*-const
                cancel-mod-+ reduce-additive-constant-< ash-to-floor |(floor x 2)|
                |(equal x (if a b c))| |(equal (if a b c) x)| |(logior 1 x)|
                mod-theorem-one-b |(mod (- x) y)| simplify-products-gather-exponents-<))


(defthmd no-duplicatesp-equal-not-member-car-cdr--thm
  (implies (no-duplicatesp-equal lst)
           (not (member-equal (car lst) (cdr lst)))))

(defthmd no-duplicatesp-equal-append-not-member-car-l1-l2--thm
  (implies
   (and (not (null (car l1)))
        (no-duplicatesp-equal (append l1 l2)))
   (not (member-equal (car l1) l2))))

(defthmd no-duplicatesp-equal-append-not-member-car-l2-l1--thm
  (implies
   (and (not (null (car l2)))
        (no-duplicatesp-equal (append l1 l2)))
   (not (member-equal (car l2) l1))))


(defthmd no-duplicatesp-equal-append--thm
  (implies (no-duplicatesp-equal (append l1 l2))
           (and (no-duplicatesp-equal l1)
                (no-duplicatesp-equal l2))))


(defthmd no-duplicatesp-equal-append-permute--thm
  (implies (no-duplicatesp-equal (append l1 l2))
           (no-duplicatesp-equal (append l2 l1))))


(defthmd no-duplicatesp-equal-append-permute-3--thm
  (implies (no-duplicatesp-equal (append l1 l2 l3))
           (no-duplicatesp-equal (append l2 l3 l1))))


(defthmd mv-nth-1-is-cadr--thm
  (= (mv-nth 1 lst) (cadr lst)))


(defthm arr_sz-integerp--thm
  (integerp (ARR_SZ)))

(defthm arr_sz-gt-0--thm
  (< 0 (ARR_SZ)))


(defthm append-of-integer-listps--thm
  (implies
   (and (integer-listp lst1)
        (integer-listp lst2))
   (integer-listp (append lst1 lst2))))


(defthm cdr-consp-len--thm
  (implies (consp lst)
           (= (len (cdr lst)) (1- (len lst)))))


(defthmd consp-len-gt-0--thm
  (implies (consp lst)
           (> (len lst) 0)))


(DEFUN ARRAY-OF-U64P (ARR)
  (OR (NULL ARR)
      (AND (ARCDP ARR)
           (CONSP (CAR ARR))
           (INTEGERP (CAR (CAR ARR)))
           (<= 0 (CAR (CAR ARR)))
           (< (CAR (CAR ARR)) (ARR_SZ))
           (UNSIGNED-BYTE-P 64 (CDR (CAR ARR)))
           (ARRAY-OF-U64P (CDR ARR)))))

(defthm array-of-u64p-arcdp--thm
  (implies (array-of-u64p arr)
           (arcdp arr)))

(defthm array-of-u64p-true-listp--thm
  (implies (array-of-u64p arr)
           (true-listp arr)))


(defthmd array-of-u64p-ag-integerp--thm
  (implies (array-of-u64p arr)
           (integerp (ag i arr)))
  :hints (("Goal" :in-theory (e/d (ag ag-aux)))))


(defthmd array-of-u64p-ag-acl2-numberp--thm
  (implies (array-of-u64p arr)
           (acl2-numberp (ag i arr)))
  :hints (("Goal" :in-theory (e/d (ag ag-aux)))))


(defthmd array-of-u64p-ag-ge-0--thm
  (implies (array-of-u64p arr)
           (<= 0 (ag i arr)))
  :hints (("Goal" :in-theory (e/d (ag ag-aux)))))

(defthm array-of-u64p-car-nth-integer--thm
  (implies
   (and (array-of-u64p arr)
        (<= 0 i)
        (< i (len arr)))
   (integerp (car (nth i arr)))))

(defthm array-of-u64p-car-car-integerp--thm
  (implies
   (and (array-of-u64p arr)
        (not (null arr)))
   (integerp (car (car arr)))))

(defthm array-of-u64p-cdr-car-integerp--thm
  (implies
   (and (array-of-u64p arr)
        (not (null arr)))
   (integerp (cdr (car arr)))))


(defthm array-of-u64p-car-nth-ge-0--thm
  (implies (array-of-u64p arr)
           (<= 0 (car (nth i arr)))))


(defthm car-nth-array-of-u64p-type--thm
  (implies (array-of-u64p arr)
           (or (integerp (car (nth j arr)))
               (null (car (nth j arr))))))

(defthm array-of-u64p-nthcdr--thm
  (implies (array-of-u64p arr)
           (array-of-u64p (nthcdr j arr))))

(defthm array-of-u64p-car-car-<<-car-nth--thm
  (implies
   (and (array-of-u64p arr)
        (not (null arr))
        (integerp j) (< 0 j))
   (acl2::<< (car (car arr)) (car (nth j arr)))))


(defthm as-preserves-array-of-u64p--thm
  (implies
   (and (array-of-u64p arr)
        (integerp j) (<= 0 j) (< j (ARR_SZ))
        (unsigned-byte-p 64 v))
   (array-of-u64p (as j v arr)))
  :hints (("Goal" :in-theory (e/d (as as-aux ag ag-aux arcdp) ()))))


(defun anext-arrp-helper (arr j)
  (cond ((not (true-listp arr)) nil)
        ((null arr) t)
        ((not (and (integerp j) (<= 0 j))) nil)
        ((not (consp (car arr))) nil)
        ((not (= (car (car arr)) j)) nil)
        ((not (integerp (cdr (car arr)))) nil)
        ((<= (cdr (car arr)) 0) nil)
        ((>= (cdr (car arr)) (ARR_SZ)) nil)
        (t (anext-arrp-helper (cdr arr) (1+ j)))))


(defthm anext-arrp-helper-arcdp--thm
  (implies (anext-arrp-helper arr j)
           (arcdp arr)))

(defthm anext-arrp-helper-true-listp--thm
  (implies (anext-arrp-helper arr j)
           (true-listp arr)))


(defthmd anext-arrp-helper-car-car-integerp--thm
  (implies
   (and (anext-arrp-helper arr j)
        (not (null arr)))
   (integerp (car (car arr)))))

(defthm anext-arrp-helper-car-nth-integer--thm
  (implies
   (and (anext-arrp-helper arr j)
        (<= 0 k)
        (< k (len arr)))
   (integerp (car (nth k arr)))))

(defthm anext-arrp-helper-car-nth--thm
  (implies
   (and (integerp k) (<= 0 k) (< k (len arr))
        (anext-arrp-helper arr j))
   (= (car (nth k arr)) (+ j k))))

(defthm anext-arrp-helper-cdr-nth-integerp--thm
  (implies
   (and (<= 0 k)
        (< k (len arr))
        (anext-arrp-helper arr j))
   (integerp (cdr (nth k arr)))))

(defthm anext-arrp-helper-cdr-nth-ge-0--thm
  (implies (anext-arrp-helper arr j)
           (<= 0 (cdr (nth k arr)))))

(defthm anext-arrp-helper-cdr-nth-gt-0--thm
  (implies
   (and (<= 0 k)
        (< k (len arr))
        (anext-arrp-helper arr j))
   (< 0 (cdr (nth k arr)))))

(defthm anext-arrp-helper-cdr-lt-ARR_SZ--thm
  (implies (anext-arrp-helper arr j)
           (< (cdr (nth k arr)) (ARR_SZ))))

(defthm anext-arrp-helper-car-car-<<-car-nth--thm
  (implies
   (and (anext-arrp-helper arr j)
        (integerp k) (< 0 k) (< k (1- (len arr))))
   (acl2::<< (car (car arr)) (car (nth k arr)))))

(defthm anext-arrp-helper-car-nth-<<-car-nth-plus-1--thm
  (implies
   (and (anext-arrp-helper arr j)
        (integerp k) (<= 0 k) (< k (1- (len arr))))
   (acl2::<< (car (nth k arr)) (car (nth (1+ k) arr)))))

(defthm anext-arrp-helper-nthcdr--thm
  (implies
   (and (integerp k) (<= 0 k)
        (anext-arrp-helper arr j))
   (anext-arrp-helper (nthcdr k arr) (+ j k))))

(defthm anext-arrp-helper-take--thm
  (implies
   (and (< k (len arr))
        (anext-arrp-helper arr j))
   (anext-arrp-helper (take k arr) j)))


(defthm anext-arrp-helper-car-nth-ge-0--thm
  (implies
   (and (integerp k) (<= 0 k) (< k (len arr))
        (anext-arrp-helper arr j))
   (<= 0 (car (nth k arr)))))


(defthmd anext-arrp-helper-append-2-take-nthcdr--thm
  (implies
   (and (true-listp arr)
        (integerp j) (<= 0 j) (< j (len arr))
        (integerp m))
   (= (anext-arrp-helper (append (take j arr) (nthcdr j arr)) m)
      (and (anext-arrp-helper (take j arr) m) (anext-arrp-helper (nthcdr j arr) (+ j m))))))

(defthmd anext-arrp-helper-take-list-nthcdr--thm
  (implies
   (and (true-listp arr)
        (integerp j) (<= 0 j) (< j (len arr))
        (integerp m))
   (= (anext-arrp-helper arr m)
      (and (anext-arrp-helper (take j arr) m)
           (anext-arrp-helper (list (nth j arr)) (+ j m))
           (anext-arrp-helper (nthcdr (1+ j) arr) (+ j m 1))))))

(DEFTHMD ANEXT-ARRP-HELPER-APPEND-3-TAKE-LIST-NTHCDR--THM
  (IMPLIES
   (AND (TRUE-LISTP ARR)
        (INTEGERP J) (<= 0 J) (< J (LEN ARR))
        (INTEGERP M))
   (= (ANEXT-ARRP-HELPER (APPEND (TAKE J ARR) (LIST (NTH J ARR)) (NTHCDR (1+ J) ARR)) M)
      (AND (ANEXT-ARRP-HELPER (TAKE J ARR) M)
           (ANEXT-ARRP-HELPER (LIST (NTH J ARR)) (+ J M))
           (ANEXT-ARRP-HELPER (NTHCDR (1+ J) ARR) (+ J M 1)))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (= (APPEND (TAKE J ARR) (LIST (NTH J ARR)) (NTHCDR (1+ J) ARR)) ARR)
          :HINTS (("Goal" :USE (:INSTANCE ACL2::APPEND-3-TAKE-LIST-NTH-NTHCDR--THM
                                           (I J)
                                           (LST ARR)))))
  (:DIVE 1 1)
  (:= ARR) :TOP
  (:PROVE :HINTS (("Goal" :USE (:INSTANCE ANEXT-ARRP-HELPER-TAKE-LIST-NTHCDR--THM))))))


(defthm anext-arrp-helper-ag-integerp--thm
  (implies (anext-arrp-helper arr j)
           (integerp (ag k arr)))
  :hints (("Goal" :in-theory (e/d (ag ag-aux)))))


(defthmd anext-arrp-helper-ag-acl2-numberp--thm
  (implies (anext-arrp-helper arr j)
           (acl2-numberp (ag k arr)))
  :hints (("Goal" :in-theory (e/d (ag ag-aux)))))


(DEFTHM ANEXT-ARRP-HELPER-AG-CAR-NTH-EQ--THM
  (IMPLIES
   (AND (INTEGERP K)
        (<= 0 K)
        (< K (LEN ARR))
        (ANEXT-ARRP-HELPER ARR J))
   (= (AG (CAR (NTH K ARR)) ARR) (CDR (NTH K ARR))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (ARCDP ARR))
  (:CLAIM (NOT (EQUAL (CDR (CAR ARR)) (AIFRP-TAG))))
  (:PROVE :HINTS (("Goal" :USE (:INSTANCE ARCDP-AG-KEY-IS-CDR-OF-NTH--THM (LST ARR)))))))


(DEFTHM ANEXT-ARRP-HELPER-AG-CAR-NTH-GT-0--THM
  (IMPLIES
   (AND (INTEGERP K)
        (<= 0 K)
        (< K (LEN ARR))
        (ANEXT-ARRP-HELPER ARR J))
   (< 0 (AG (CAR (NTH K ARR)) ARR)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (= (AG (CAR (NTH K ARR)) ARR) (CDR (NTH K ARR)))
    :HINTS (("Goal" :USE (:INSTANCE ANEXT-ARRP-HELPER-AG-CAR-NTH-EQ--THM))))
  :BASH))


(defthm anext-arrp-helper-ag-ge-0--thm
  (implies
   (anext-arrp-helper arr j)
   (<= 0 (ag i arr)))
  :hints (("Goal" :in-theory (e/d (ag ag-aux) ()))))

(defthm anext-arrp-helper-ag-lt-ARR_SZ--thm
  (implies
   (and
    (anext-arrp-helper arr j))
   (< (ag i arr) (ARR_SZ)))
  :hints (("Goal" :in-theory (e/d (ag ag-aux) ()))))


(DEFTHM ANEXT-ARRP-HELPER-AG-GT-0--THM
  (IMPLIES
   (AND (INTEGERP K)
        (<= 0 K)
        (< K (LEN ARR))
        (ANEXT-ARRP-HELPER ARR J))
   (< 0 (AG (+ J K) ARR)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (= (CAR (NTH K ARR)) (+ J K))
     :HINTS (("Goal" :USE (:INSTANCE ANEXT-ARRP-HELPER-CAR-NTH--THM))))
  (:CLAIM (< 0 (AG (CAR (NTH K ARR)) ARR))
     :HINTS (("Goal" :USE (:INSTANCE ANEXT-ARRP-HELPER-AG-CAR-NTH-GT-0--THM))))
  :BASH))


(defun anext-arrp (arr)
  (anext-arrp-helper arr 0))


(defthm anext-arrp-car-nth--thm
  (implies
   (and (integerp k) (<= 0 k) (< k (len arr))
        (anext-arrp arr))
   (= (car (nth k arr)) k))
  :hints (("Goal" :use (:instance anext-arrp-helper-car-nth--thm (j 0)))))


(defthmd true-listp-car-last-eq-nth-len-minus-1--thm
  (= (car (last lst)) (nth (1- (len lst)) lst)))

    
(defthm anext-arrp-cdr-nth--thm
  (implies
   (and (integerp k) (<= 0 k) (< k (len arr))
        (anext-arrp arr))
   (integerp (cdr (nth k arr))))
  :hints (("Goal" :use (:instance anext-arrp-helper-cdr-nth-integerp--thm (j 0)))))


(DEFTHMD ANEXT-ARRP-CDR-NTH-NE-AIFRP-TAG--THM
  (IMPLIES
   (AND (<= 0 K)
        (< K (LEN ARR))
        (ANEXT-ARRP ARR))
   (NOT (= (CDR (NTH K ARR)) (AIFRP-TAG))))
  :INSTRUCTIONS
  (:PROMOTE
   (:CLAIM (INTEGERP (CDR (NTH K ARR))))
   :BASH))


(defthm anext-arrp-true-listp--thm
  (implies (anext-arrp arr)
           (true-listp arr)))


(defthm anext-arrp-consp--thm
  (implies
   (and (anext-arrp arr)
        (< 0 (len arr)))
   (consp arr)))


;; AP
(defthmd anext-arrp-arcdp--thm
  (implies (anext-arrp arr)
           (arcdp arr))
 :hints (("Goal" :use (:instance anext-arrp-helper-arcdp--thm (j 0))))
 :rule-classes ((:forward-chaining :trigger-terms ((anext-arrp arr))) :rewrite))


(defthmd anext-arrp-append-2-take-nthcdr--thm
  (implies
   (and (true-listp arr)
        (integerp j) (<= 0 j) (< j (len arr)))
   (= (anext-arrp (append (take j arr) (nthcdr j arr)))
      (and (anext-arrp-helper (take j arr) 0) (anext-arrp-helper (nthcdr j arr) j))))
  :hints (("Goal" :use (:instance anext-arrp-helper-append-2-take-nthcdr--thm (m 0)))))

(defthmd anext-arrp-append-3-take-list-nthcdr--thm
  (implies
   (and (true-listp arr)
        (integerp j) (<= 0 j) (< j (len arr)))
   (= (anext-arrp (append (take j arr) (list (nth j arr)) (nthcdr (1+ j) arr)))
      (and (anext-arrp-helper (take j arr) 0)
           (anext-arrp-helper (list (nth j arr)) j)
           (anext-arrp-helper (nthcdr (1+ j) arr) (1+ j)))))
  :hints (("Goal" :use (:instance anext-arrp-helper-append-3-take-list-nthcdr--thm (m 0)))))


(defthmd anext-arrp-ag--thm
  (implies
   (and (anext-arrp arr)
        (integerp k) (<= 0 k) (< k (len arr)))
   (= (ag k arr) (cdr (nth k arr))))
  :hints (("Goal" :use (:instance arcdp-ag-key-is-cdr-of-nth--thm (lst arr)))))

(DEFTHM ANEXT-ARRP-AG-IS-INTEGERP--THM
  (IMPLIES (ANEXT-ARRP ARR)
           (INTEGERP (AG K ARR))))


(defthm anext-arrp-ag-ge-0--thm
  (implies (anext-arrp arr)
           (<= 0 (ag i arr)))
  :hints (("Goal" :use (:instance anext-arrp-helper-ag-ge-0--thm (j 0)))))

(DEFTHM ANEXT-ARRP-AG-GT-0--THM
  (IMPLIES
   (AND (ANEXT-ARRP ARR)
        (INTEGERP K)
        (<= 0 K)
        (< K (LEN ARR)))
   (< 0 (AG K ARR)))
 :INSTRUCTIONS
 (:PROMOTE
   (:CONTRAPOSE 1)
   (:DIVE 1)
   (:REWRITE ANEXT-ARRP)
   :TOP (:CONTRAPOSE 1)
   (:PROVE :HINTS (("Goal" :USE (:INSTANCE ANEXT-ARRP-HELPER-AG-GT-0--THM
                                           (J 0))))))
:rule-classes ((:forward-chaining :trigger-terms ((anext-arrp arr))) :rewrite))


(defthm anext-arrp-ag-lt-ARR_SZ--thm
  (implies (anext-arrp arr)
           (< (ag i arr) (ARR_SZ)))
  :hints (("Goal" :use (:instance anext-arrp-helper-ag-lt-ARR_SZ--thm (j 0))))
  :rule-classes ((:forward-chaining :trigger-terms ((ag i arr))) :rewrite))


(DEFTHMD ANEXT-ARRP-AS-HELPER--THM
  (IMPLIES
   (AND (ANEXT-ARRP ARR)
        (INTEGERP K) (<= 0 K) (< K (LEN ARR))
        (< 0 V))
   (= (AS (CAR (NTH K ARR)) V ARR)
      (UPDATE-NTH K (CONS (CAR (NTH K ARR)) V) ARR)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (ARCDP ARR))
  (:CLAIM (NOT (= V (DEFAULT-GET-VALU))))
  (:CLAIM (ATOM (CAR (NTH K ARR))))
  (:CLAIM (NOT (EQUAL V (AIFRP-TAG))))
  (:CLAIM (NOT (= (CDR (NTH K ARR)) (AIFRP-TAG)))
   :HINTS (("Goal" :USE (:INSTANCE ANEXT-ARRP-CDR-NTH-NE-AIFRP-TAG--THM))))
  (:PROVE :HINTS (("Goal" :USE (:INSTANCE ARCDP-AS-K-IS-UPDATE-NTH-K--THM
                                           (LST ARR)))))))

(defthmd anext-arrp-as--thm
  (implies
   (and (anext-arrp arr)
        (integerp k) (<= 0 k) (< k (len arr))
        (< 0 v))
   (= (as k v arr)
      (update-nth k (cons k v) arr)))
  :hints (("Goal" :use (:instance anext-arrp-as-helper--thm))))


(defthm anext-arrp-update-nth-k-car-nth-j--thm
  (implies
   (and (anext-arrp arr)
        (integerp k)
        (<= 0 k)
        (integerp j)
        (<= 0 j)
        (< j (len arr)))
   (= (car (nth j (update-nth k (cons k v) arr))) j)))

(defthm anext-arrp-update-nth-k-cdr-nth-j--thm
  (implies
   (and (anext-arrp arr) (integerp v)
        (integerp k)
        (integerp j) (<= 0 j) (< j (len arr)))
   (integerp (cdr (nth j (update-nth k (cons k v) arr))))))


(defthm anext-arrp-as-k-car-nth-j--thm
  (implies
   (and (anext-arrp arr)
        (< 0 v)
        (integerp k) (<= 0 k) (< k (len arr))
        (integerp j) (<= 0 j) (< j (len arr)))
   (= (car (nth j (as k v arr))) j))
  :hints (("Goal" :in-theory (e/d (anext-arrp-as--thm) ()))))

(defthm anext-arrp-as-k-cdr-nth-j--thm
  (implies
   (and (anext-arrp arr) (integerp v) (< 0 v)
        (integerp k) (<= 0 k) (< k (len arr))
        (integerp j)
        (< j (len arr)))
   (integerp (cdr (nth j (as k v arr)))))
  :hints (("Goal" :in-theory (e/d (anext-arrp-as--thm) ()))))
 

(DEFTHM AS-PRESERVES-ANEXT-ARRP--THM
  (IMPLIES
   (AND (ANEXT-ARRP ARR)
        (INTEGERP K) (<= 0 K) (< K (LEN ARR))
        (INTEGERP V) (< 0 V) (< V (ARR_SZ)))
   (ANEXT-ARRP (AS K V ARR)))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1)
  (:CLAIM (= (AS K V ARR) (UPDATE-NTH K (CONS K V) ARR))
          :HINTS (("Goal" :USE (:INSTANCE ANEXT-ARRP-AS--THM))))
  (:= (UPDATE-NTH K (CONS K V) ARR))
  (:CLAIM
     (= (APPEND (TAKE K ARR) (LIST (CONS K V)) (NTHCDR (1+ K) ARR))
        (UPDATE-NTH K (CONS K V) ARR))
     :HINTS (("Goal" :USE (:INSTANCE ACL2::UPDATE-NTH-APPEND-TAKE-NTHCDR--THM
                                      (I K)
                                      (LST ARR)
                                      (Y (CONS K V))))))
  :TOP (:CLAIM (TRUE-LISTP ARR))
  (:CLAIM (TRUE-LISTP (UPDATE-NTH K (CONS K V) ARR)))
  (:CLAIM (= (LEN (UPDATE-NTH K (CONS K V) ARR))
             (LEN ARR)))
  (:CLAIM
    (= (ANEXT-ARRP (APPEND (TAKE K (UPDATE-NTH K (CONS K V) ARR))
                           (LIST (NTH K (UPDATE-NTH K (CONS K V) ARR)))
                           (NTHCDR (1+ K)
                                   (UPDATE-NTH K (CONS K V) ARR))))
       (AND (ANEXT-ARRP-HELPER (TAKE K (UPDATE-NTH K (CONS K V) ARR)) 0)
            (ANEXT-ARRP-HELPER (LIST (NTH K (UPDATE-NTH K (CONS K V) ARR))) K)
            (ANEXT-ARRP-HELPER (NTHCDR (1+ K) (UPDATE-NTH K (CONS K V) ARR)) (1+ K))))
    :HINTS
    (("Goal" :USE (:INSTANCE ANEXT-ARRP-APPEND-3-TAKE-LIST-NTHCDR--THM
                             (J K)
                             (ARR (UPDATE-NTH K (CONS K V) ARR))))))
  (:CONTRAPOSE 13)
  (:DIVE 1 1 1 1)
  (:= (TAKE K ARR))
  :UP (:DIVE 2 1 1)
  (:= (CONS K V))
  :UP :UP (:DIVE 2)
  (:= (NTHCDR (+ 1 K) ARR))
  :TOP (:DIVE 1 2 1 1)
  (:= (TAKE K ARR))
  :UP (:= T)
  :UP (:DIVE 2 1 1 1)
  (:= (CONS K V))
  :UP :UP (:= T)
  :UP (:DIVE 2 1)
  (:= (NTHCDR (+ 1 K) ARR))
  :UP
  (:= T)
  :TOP (:CONTRAPOSE 13)
  :BASH))


(DEFTHM ANEXT-ARRP-AS-CONSP--THM
  (IMPLIES
   (AND (ANEXT-ARRP ARR)
        (INTEGERP K) (<= 0 K) (< K (LEN ARR))
        (INTEGERP V) (< 0 V) (< V (ARR_SZ)))
   (CONSP (AS K V ARR)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (ANEXT-ARRP (AS K V ARR))
          :HINTS (("Goal" :USE (:INSTANCE AS-PRESERVES-ANEXT-ARRP--THM))))
  :BASH))


(defthm anext-arrp-as-len--thm
  (implies
   (and (anext-arrp arr)
        (integerp k) (<= 0 k) (< k (len arr))
        (< 0 v))
   (= (len (as k v arr)) (len arr)))
 :hints (("Goal" :in-theory (e/d (anext-arrp-as--thm) (len)))))

(in-theory (disable anext-arrp-helper))
(in-theory (disable anext-arrp))


(defun asetp (aset)
  (and (consp aset)
       (arcdp aset)
       (anext-arrp (ag 'anext aset))
       (= (len (ag 'anext aset)) (ARR_SZ))
       (array-of-u64p (ag 'avals aset))
       (integerp (ag 'free_lst aset))
       (< 0 (ag 'free_lst aset))
       (<= (ag 'free_lst aset) (ARR_SZ))
       (integerp (ag 'used_lst aset))
       (< 0 (ag 'used_lst aset))
       (<= (ag 'used_lst aset) (ARR_SZ))
       (integerp (ag 'err aset))
       (< 0 (ag 'err aset))))


(defthm free_head-integerp--thm
  (integerp (free_head aset)))

(defthm free_head-gt-0--thm
  (implies (asetp aset)   
           (< 0 (free_head aset)))
  :hints (("Goal" :in-theory (e/d (free_head) ())))
  :rule-classes ((:forward-chaining :trigger-terms ((asetp aset))) :rewrite))

(defthm free_head-le-ARR_SZ--thm
  (implies (asetp aset)   
           (<= (free_head aset) (ARR_SZ)))
  :hints (("Goal" :in-theory (e/d (free_head) ())))
  :rule-classes ((:forward-chaining :trigger-terms ((asetp aset))) :rewrite))

(DEFTHMD FREE_HEAD-OPENER--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (AG 'FREE_LST ASET) (ARR_SZ)))
   (= (FREE_HEAD ASET)
      (AG (AG 'FREE_LST ASET)
          (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1)
  (:REWRITE FREE_HEAD)
  :S
  (:CLAIM (INTEGERP (AG (AG 'FREE_LST ASET)
                        (AG 'ANEXT ASET))))
  (:CLAIM (<= 0
              (AG (AG 'FREE_LST ASET)
                  (AG 'ANEXT ASET))))
  (:CLAIM (< (AG (AG 'FREE_LST ASET)
                 (AG 'ANEXT ASET))
             (EXPT 2 64)))
  (:REWRITE BITS-ELIM--THM)
  :TOP :BASH))

(defthm free_head-eq-ARR_SZ-iff--thm
  (implies (asetp aset)
           (iff (= (free_head aset) (ARR_SZ)) (= (ag 'free_lst aset) (ARR_SZ))))
  :hints (("Goal" :in-theory (e/d (free_head) ()))))

(defthmd free_head-gt-0-iff--thm
  (implies (asetp aset)
           (iff (< 0 (free_head aset)) (< 0 (ag 'free_lst aset))))
  :hints (("Goal" :in-theory (e/d (free_head) ()))))

(defthm free_head-lt-ARR_SZ-iff--thm
  (implies (asetp aset)
           (iff (< (free_head aset) (ARR_SZ)) (< (ag 'free_lst aset) (ARR_SZ))))
  :hints (("Goal" :in-theory (e/d (free_head) ()))))

;; AP
(defthmd free_head-lt-ARR_SZ-iff-free_lst-ne-ARR_SZ--thm
  (implies (asetp aset)
           (iff (< (free_head aset) (ARR_SZ)) (not (= (ag 'free_lst aset) (ARR_SZ)))))
  :hints (("Goal" :in-theory (e/d (free_head) ()))))

(defthm free_head-as-avals-irrelevant--thm
  (= (free_head (as 'avals varr aset))
     (free_head aset))
  :hints (("Goal" :in-theory (e/d (free_head) ()))))

(defthm free_head-as-used_lst-irrelevant--thm
   (= (free_head (as 'used_lst v aset))
      (free_head aset))
  :hints (("Goal" :in-theory (e/d (free_head) ()))))


(defthm used_head-integerp--thm
  (integerp (used_head aset)))

(defthm used_head-gt-0--thm
  (implies (asetp aset)   
           (< 0 (used_head aset)))
  :hints (("Goal" :in-theory (e/d (used_head) ())))
  :rule-classes ((:forward-chaining :trigger-terms ((asetp aset))) :rewrite))

(defthm used_head-le-ARR_SZ--thm
  (implies (asetp aset)   
           (<= (used_head aset) (ARR_SZ)))
  :hints (("Goal" :in-theory (e/d (used_head) ())))
  :rule-classes ((:forward-chaining :trigger-terms ((asetp aset))) :rewrite))

(DEFTHMD USED_HEAD-OPENER--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (AG 'USED_LST ASET) (ARR_SZ)))
   (= (USED_HEAD ASET)
      (AG (AG 'USED_LST ASET)
          (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1)
  (:REWRITE USED_HEAD)
  :S
  (:CLAIM (INTEGERP (AG (AG 'USED_LST ASET)
                        (AG 'ANEXT ASET))))
  (:CLAIM (<= 0
              (AG (AG 'USED_LST ASET)
                  (AG 'ANEXT ASET))))
  (:CLAIM (< (AG (AG 'USED_LST ASET)
                 (AG 'ANEXT ASET))
             (EXPT 2 64)))
  (:REWRITE BITS-ELIM--THM)
  :TOP :BASH))

(defthm used_head-eq-ARR_SZ-iff--thm
  (implies (asetp aset)
           (iff (= (used_head aset) (ARR_SZ)) (= (ag 'used_lst aset) (ARR_SZ))))
  :hints (("Goal" :in-theory (e/d (used_head) ()))))

(defthmd used_head-gt-0-iff--thm
  (implies (asetp aset)
           (iff (< 0 (used_head aset)) (< 0 (ag 'used_lst aset))))
  :hints (("Goal" :in-theory (e/d (used_head) ()))))

(defthm used_head-lt-ARR_SZ-iff--thm
  (implies (asetp aset)
           (iff (< (used_head aset) (ARR_SZ)) (< (ag 'used_lst aset) (ARR_SZ))))
  :hints (("Goal" :in-theory (e/d (used_head) ()))))

;; AP
(defthmd used_head-lt-ARR_SZ-iff-used_lst-ne-ARR_SZ--thm
  (implies (asetp aset)
           (iff (< (used_head aset) (ARR_SZ)) (not (= (ag 'used_lst aset) (ARR_SZ)))))
  :hints (("Goal" :in-theory (e/d (used_head) ()))))

(defthm used_head-as-avals-irrelevant--thm
  (= (used_head (as 'avals varr aset))
     (used_head aset))
  :hints (("Goal" :in-theory (e/d (used_head) ()))))

(defthm used_head-as-free_lst-irrelevant--thm
  (= (used_head (as 'free_lst v aset))
     (used_head aset))
  :hints (("Goal" :in-theory (e/d (used_head) ()))))


(defun anext-wellformedp (aset)
  (and (asetp aset)
       (no-duplicatesp-equal (arcdp-cdrs (ag 'anext aset)))))


(defmacro aset-free-to-used-preconditionp (aset)
  `(and (= (ag 'err ,aset) 1)
	(< (free_head ,aset) (ARR_SZ))
        (< (ag 'free_lst ,aset) (ARR_SZ))
        (or (and (= (free_head ,aset) (ag 'free_lst ,aset))
                 (= (ag (free_head ,aset) (ag 'anext ,aset))
                    (free_head ,aset))
                 )
            (and (not (= (free_head ,aset) (ag 'free_lst ,aset)))
                 (not (= (ag (free_head ,aset) (ag 'anext ,aset))
                         (free_head ,aset)))
                 (= (ag (ag 'free_lst ,aset) (ag 'anext ,aset))
                    (free_head ,aset))
                 ))
        (or (and (= (used_head ,aset) (ARR_SZ))
                 (= (ag 'used_lst ,aset) (ARR_SZ)))
            (and (< (used_head ,aset) (ARR_SZ))
                 (< (ag 'used_lst ,aset) (ARR_SZ))
                 (= (ag (ag 'used_lst ,aset) (ag 'anext ,aset))
                    (used_head ,aset))
                 ))
        (not (= (free_head ,aset) (used_head ,aset)))
        (not (= (free_head ,aset) (ag 'used_lst ,aset)))
        (not (= (ag 'free_lst ,aset) (used_head ,aset)))
        (not (= (ag 'free_lst ,aset) (ag 'used_lst ,aset)))))


;; defun aset_transfer-1-0-preconditionp (aset)

(defmacro aset-used-to-free-preconditionp (aset)
  `(and (= (ag 'err ,aset) 1)
	(< (used_head ,aset) (ARR_SZ))
        (< (ag 'used_lst ,aset) (ARR_SZ))
        (or (and (= (used_head ,aset) (ag 'used_lst ,aset))
                 (= (ag (used_head ,aset) (ag 'anext ,aset))
                    (used_head ,aset))
                 )
            (and (not (= (used_head ,aset) (ag 'used_lst ,aset)))
                 (not (= (ag (used_head ,aset) (ag 'anext ,aset))
                         (used_head ,aset)))
                 (= (ag (ag 'used_lst ,aset) (ag 'anext ,aset))
                    (used_head ,aset))
                 ))
        (or (and (= (free_head ,aset) (ARR_SZ))
                 (= (ag 'free_lst ,aset) (ARR_SZ)))
            (and (< (free_head ,aset) (ARR_SZ))
                 (< (ag 'free_lst ,aset) (ARR_SZ))
                 (= (ag (ag 'free_lst ,aset) (ag 'anext ,aset))
                    (free_head ,aset))
                 ))
        (not (= (used_head ,aset) (free_head ,aset)))
        (not (= (used_head ,aset) (ag 'free_lst ,aset)))
        (not (= (ag 'used_lst ,aset) (free_head ,aset)))
        (not (= (ag 'used_lst ,aset) (ag 'free_lst ,aset)))))


(defthmd asetp-consp-car--thm
  (implies (asetp aset)
           (consp (car aset)))
  :hints (("Goal" :in-theory (e/d (ag ag-aux) ()))))

(defthmd asetp-consp-cadr--thm
  (implies (asetp aset)
           (consp (cadr aset)))
  :hints (("Goal" :in-theory (e/d (ag ag-aux) ()))))


(defthm aset-ag-anext-is-anext-arrp--thm
  (implies (asetp aset)
           (anext-arrp (ag 'anext aset))))


(defthmd aset-ag-anext-is-arcdp--thm
  (implies (asetp aset)
           (arcdp (ag 'anext aset))))

(defthm aset-ag-index-of-anext-is-integerp--thm
  (implies
   (and (asetp aset)
        (integerp idx))
   (integerp (ag idx (ag 'anext aset))))
  :rule-classes ((:forward-chaining :trigger-terms ((ag idx (ag 'anext aset)))) :rewrite))

(defthmd aset-ag-index-of-anext-is-acl2-numberp--thm
  (implies (asetp aset)
           (acl2-numberp (ag idx (ag 'anext aset))))
  :rule-classes ((:forward-chaining :trigger-terms ((ag idx (ag 'anext aset)))) :rewrite))

(defthm aset-ag-index-of-anext-gt-0--thm
  (implies
   (and (asetp aset)
        (integerp idx) (<= 0 idx) (< idx (ARR_SZ)))
   (> (ag idx (ag 'anext aset)) 0))
  :rule-classes ((:forward-chaining :trigger-terms ((ag idx (ag 'anext aset)))) :rewrite))

(DEFTHM ASET-AG-INDEX-OF-ANEXT-LT-ARR_SZ--THM
  (IMPLIES (ASETP ASET)
           (< (AG IDX (AG 'ANEXT ASET)) (ARR_SZ)))
 :INSTRUCTIONS
 (:PROMOTE
    (:CLAIM (ANEXT-ARRP (AG 'ANEXT ASET)))
    (:PROVE :HINTS
     (("Goal" :USE (:INSTANCE ANEXT-ARRP-AG-LT-ARR_SZ--THM (I IDX)
                              (ARR (AG 'ANEXT ASET)))))))
 :rule-classes ((:forward-chaining :trigger-terms ((ag idx (ag 'anext aset)))) :rewrite))


(defthmd aset-ag-avals-is-array-u64p--thm
  (implies (asetp aset)
           (array-of-u64p (ag 'avals aset))))


(defthmd aset-ag-avals-is-arcdp--thm
  (implies (asetp aset)
           (arcdp (ag 'avals aset))))

(defthm aset-ag-index-of-avals-is-integerp--thm
  (implies (asetp aset)
           (integerp (ag idx (ag 'avals aset))))
  :rule-classes ((:forward-chaining :trigger-terms ((ag idx (ag 'avals aset)))) :rewrite))


(DEFTHMD ASETP-CDR--THM
  (IMPLIES (ASETP ASET)
           (CDR ASET))
  :INSTRUCTIONS
  (:PROMOTE
   (:CLAIM (CONSP (CAR ASET)) :hints (("Goal" :use (:instance asetp-consp-car--thm))))
   (:CLAIM (CONSP (CADR ASET)) :hints (("Goal" :use (:instance asetp-consp-cadr--thm))))
   :BASH))


(DEFTHM ASET-AG-ANEXT-IS-ANEXT-ARRP--THM
  (IMPLIES (ASETP ASET)
           (ANEXT-ARRP (AG 'ANEXT ASET))))


(DEFTHM ASET-AG-AVALS-IS-ARRAY-OF-U64P--THM
  (IMPLIES (ASETP ASET)
           (ARRAY-OF-U64P (AG 'AVALS  ASET))))


(defthm asetp-len-gt-2--thm
  (implies (asetp aset)
           (cdr (cdr aset)))
  :hints (("Goal" :use
           (:instance arcdp-len-gt-2--thm (a 'anext) (b 'avals) (c 'free_lst) (r aset)))))

(defthm as-anext-consp--thm
  (implies
   (and (asetp aset)
        (true-listp v))
   (consp (as 'anext v aset)))
  :hints (("Goal" :in-theory (e/d (as) ()))))


(defthm as-avals-consp--thm
  (implies
   (and (asetp aset)
        (true-listp v))
   (consp (as 'avals v aset)))
 :hints (("Goal" :in-theory (e/d (as) ()))))


(DEFTHM AS-ANEXT-PRESERVES-ARCDP--THM
  (IMPLIES (ASETP ASET)
           (ARCDP (AS 'ANEXT V ASET))) 
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (CDR (CDR ASET)) :HINTS (("Goal" :USE (:INSTANCE ASETP-LEN-GT-2--THM))))
  :PROVE :HINTS (("Goal" :USE (:INSTANCE AS-PRESERVES-ARCDP--THM) (R ASET)))))


(defthm as-anext-preserves-asetp--thm
  (implies
   (and (asetp aset)
        (anext-arrp v)
        (= (len v) (arr_sz)))
   (asetp (as 'anext v aset))))


;; Subgoal 1
(DEFTHMD AS-AVALS-PRESERVES-ASETP-AUX-1--THM
  (IMPLIES (ASETP ASET)
           (ARCDP (AS 'AVALS V ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (CDR (CDR ASET)) :HINTS (("Goal" :USE (:INSTANCE ASETP-LEN-GT-2--THM))))
  :PROVE :HINTS (("Goal" :USE (:INSTANCE AS-PRESERVES-ARCDP--THM) (R ASET)))))


(defthm as-avals-preserves-asetp--thm
  (implies
   (and (asetp aset)
        (array-of-u64p v))
   (asetp (as 'avals v aset)))
 :hints (("Subgoal 1" :use (:instance as-avals-preserves-asetp-aux-1--thm))))


(defthm as-free_lst-consp--thm
  (implies
   (and (asetp aset)
        (integerp v)
        (< 0 v))
   (consp (as 'free_lst v aset)))
 :hints (("Goal" :in-theory (e/d (as as-aux) ()))))


(DEFTHMD AS-FREE_LST-PRESERVES-ASETP-AUX-1--THM
  (IMPLIES (ASETP ASET)
           (ARCDP (AS 'FREE_LST V ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (CDR (CDR ASET)) :HINTS (("Goal" :USE (:INSTANCE ASETP-LEN-GT-2--THM))))
  :PROVE :HINTS (("Goal" :USE (:INSTANCE AS-PRESERVES-ARCDP--THM) (R ASET)))))


(defthm as-free_lst-preserves-asetp--thm
  (implies
   (and (asetp aset)
        (integerp v)
        (< 0 v)
        (<= v (ARR_SZ)))
   (asetp (as 'free_lst v aset)))
 :hints (("Subgoal 1" :use (:instance as-free_lst-preserves-asetp-aux-1--thm))))

  
(defthm as-used_lst-consp--thm
  (implies
   (and (asetp aset)
        (integerp v)
        (< 0 v))
   (consp (as 'used_lst v aset)))
 :hints (("Goal" :in-theory (e/d (as as-aux) ()))))


(DEFTHMD AS-USED_LST-PRESERVES-ASETP-AUX-1--THM
  (IMPLIES (ASETP ASET)
           (ARCDP (AS 'USED_LST V ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (CDR (CDR ASET)) :HINTS (("Goal" :USE (:INSTANCE ASETP-LEN-GT-2--THM))))
  :PROVE :HINTS (("Goal" :USE (:INSTANCE AS-PRESERVES-ARCDP--THM) (R ASET)))))


(defthm as-used_lst-preserves-asetp--thm
  (implies
   (and (asetp aset)
        (integerp v)
        (< 0 v)
        (<= v (ARR_SZ)))
   (asetp (as 'used_lst v aset)))
 :hints (("Subgoal 1" :use (:instance as-used_lst-preserves-asetp-aux-1--thm))))


(defthm as-err-consp--thm
  (implies
   (and (asetp aset)
        (integerp v)
        (< 0 v))
   (consp (as 'err v aset)))
 :hints (("Goal" :in-theory (e/d (as as-aux) ()))))


(DEFTHMD AS-ERR-PRESERVES-ASETP-AUX-1--THM
  (IMPLIES (ASETP ASET)
           (ARCDP (AS 'ERR V ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (CDR (CDR ASET)) :HINTS (("Goal" :USE (:INSTANCE ASETP-LEN-GT-2--THM))))
  :PROVE :HINTS (("Goal" :USE (:INSTANCE AS-PRESERVES-ARCDP--THM) (R ASET)))))


(defthm as-err-preserves-asetp--thm
  (implies
   (and (asetp aset)
        (integerp v)
        (< 0 v))
   (asetp (as 'err v aset)))
 :hints (("Subgoal 1" :use (:instance as-err-preserves-asetp-aux-1--thm))))


(defthm nth-1-is-cadr--thm
  (= (nth 1 lst) (cadr lst)))

(defthm nth-2-is-caddr--thm
  (= (nth 2 lst) (caddr lst)))


(defthm nth-3-is-cadddr--thm
  (= (nth 3 lst) (cadddr lst)))


;; aset-anext-list

(defun aset-anext-list (countdown idx tl aset)
  (cond ((not (and (integerp countdown) (<= 0 countdown))) nil)
        ((= 0 countdown) (list (+ (ARR_SZ) 1)))
        ((not (integerp tl)) nil)
        ((<= (ARR_SZ) tl) nil)
        ((<= idx 0) nil)
        ((<= (ARR_SZ) idx) nil)
        ((= idx tl) nil)
        (t (cons idx (aset-anext-list (1- countdown)
                                      (ag idx (ag 'anext aset))
                                      tl
                                      aset)))))


(defthm aset-anext-list-integer-listp--thm
  (implies
   (and (asetp aset)
        (integerp idx))
   (integer-listp (aset-anext-list countdown idx tl aset))))


;; contrapose this if needed

(defthm aset-anext-list-idx-eq-tl--thm
  (implies
   (and (< 0 countdown)
        (= idx tl))
   (null (aset-anext-list countdown idx tl aset))))


(defthm aset-anext-list-len--thm
  (implies (<= 0 countdown)      
           (<= (len (aset-anext-list countdown idx tl aset))
               (1+ countdown))))


(defthmd aset-anext-list-not-member-nil--thm
  (not (member-equal nil (aset-anext-list countdown idx tl aset))))

(defthm aset-anext-list-not-member-le-0--thm
  (implies (<= x 0)
           (not (member-equal x (aset-anext-list countdown idx tl aset)))))

(defthmd aset-anext-list-not-member-count1-le-countdown--thm
  (implies
   (and (integerp countdown)
        (<= count1 countdown)
        (not (= x (+ (ARR_SZ) 1)))
        (not (member-equal x (aset-anext-list countdown idx tl aset))))
   (not (member-equal x (aset-anext-list count1 idx tl aset)))))

(defthm aset-anext-list-not-member-eq-ARR_SZ--thm
  (not (member-equal (ARR_SZ) (aset-anext-list countdown idx tl aset))))


(defthmd aset-anext-list-not-member-gt-ARR_SZ-plus-1--thm
  (implies (< (+ (ARR_SZ) 1) x)
           (not (member-equal x (aset-anext-list countdown idx tl aset)))))


(defthmd aset-anext-list-anext-loop-len--thm
  (implies
   (and (integerp countdown)
        (< 0 idx)
        (< idx (ARR_SZ))
        (integerp tl)
        (< tl (ARR_SZ))
        (not (= idx tl))
        (= (ag idx (ag 'anext aset)) idx))
   (> (len (aset-anext-list countdown idx tl aset)) countdown)))


(defthm aset-anext-list-anext-loop-member-ARR_SZ-plus-1--thm
  (implies
   (and (integerp countdown)
        (< 0 countdown)
        (< 0 idx)
        (< idx (ARR_SZ))
        (integerp tl)
        (< tl (ARR_SZ))
        (not (= idx tl))
        (= (ag idx (ag 'anext aset)) idx))
   (member-equal (+ (ARR_SZ) 1) (aset-anext-list countdown idx tl aset))))


(defthmd aset-anext-list-opener--thm
  (implies
   (and (integerp countdown)
        (< 0 countdown)
        (< 0 idx)
        (< idx (ARR_SZ))
        (integerp tl)
        (< tl (ARR_SZ))
        (not (= idx tl)))
   (= (aset-anext-list countdown idx tl aset)
      (cons idx (aset-anext-list (1- countdown) (ag idx (ag 'anext aset)) tl aset)))))


(defthmd aset-anext-list-idx-member--thm
  (implies
   (and (integerp countdown)
        (< 0 countdown)
        (< 0 idx)
        (< idx (ARR_SZ))
        (integerp tl)
        (< tl (ARR_SZ))
        (not (= idx tl)))
   (member-equal idx (aset-anext-list countdown idx tl aset)))
  :hints (("Goal" :in-theory (e/d (aset-anext-list-opener--thm) ()))))

(defthm aset-anext-list-car--thm
  (implies
   (and (integerp countdown)
        (< 0 countdown)
        (< 0 idx)
        (< idx (ARR_SZ))
        (integerp tl)
        (< tl (ARR_SZ))
        (not (= idx tl)))
   (= (car (aset-anext-list countdown idx tl aset)) idx))
  :hints (("Goal" ::in-theory (e/d (aset-anext-list-opener--thm) ()))))


(defthm aset-anext-list-member-idx--thm
  (implies
   (and (integerp countdown)
        (< 0 countdown)
        (< 0 idx)
        (< idx (ARR_SZ))
        (integerp tl)
        (< tl (ARR_SZ))
        (not (= idx tl)))
   (member-equal idx (aset-anext-list countdown idx tl aset)))
  :hints (("Goal" ::in-theory (e/d (aset-anext-list-opener--thm) ()))))


(defthm aset-anext-list-not-member-idx-is-null--thm
  (implies
   (and (< 0 countdown)
        (not (member-equal idx (aset-anext-list countdown idx tl aset))))
   (null (aset-anext-list countdown idx tl aset))))


(defthm aset-anext-list-true-listp--thm
  (true-listp (aset-anext-list countdown idx tl aset)))


(defthm aset-anext-list-consp--thm
  (implies
   (and (integerp countdown)
        (< 0 countdown)
        (< 0 idx)
        (< idx (ARR_SZ))
        (integerp tl)
        (< tl (ARR_SZ))
        (not (= idx tl)))
   (consp (aset-anext-list countdown idx tl aset)))
  :hints (("Goal" :in-theory (e/d (aset-anext-list-opener--thm) ()))))


(defthm aset-anext-list-len-le-countdown-not-member-arr_sz-plus-1--thm
  (implies (<= (len (aset-anext-list countdown idx tl aset)) countdown)
           (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list countdown idx tl aset)))))


(defthmd aset-anext-list-len-le-countdown-eq-not-member-arr_sz-plus-1--thm
  (implies (<= 0 countdown)
           (= (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list countdown idx tl aset)))
              (<= (len (aset-anext-list countdown idx tl aset)) countdown))))


(defthmd aset-anext-list-len-le-countdown-minus-2-not-member-arr_sz-plus-1-aset-anext-list-countdown-minus-1--thm
  (implies (<= (len (aset-anext-list countdown idx tl aset)) (- countdown 2))
           (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list (1- countdown) idx tl aset)))))


(defthmd aset-anext-list-not-member-arr_sz-plus-1-len-lt-countdown--thm
  (implies
   (and (integerp countdown)
        (<= 0 countdown)
        (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list countdown idx tl aset))))
   (< (len (aset-anext-list countdown idx tl aset)) countdown)))


(defthm aset-anext-list-not-member-tl--thm
  (implies (<= tl (ARR_SZ))
           (not (member-equal tl (aset-anext-list countdown idx tl aset)))))


(defthmd aset-anext-list-member-integerp--thm
  (implies
   (and (asetp aset)
        (integerp idx)
        (member-equal x (aset-anext-list countdown idx tl aset)))
   (integerp x)))


(defthm aset-anext-list-member-gt-0--thm
  (implies (member-equal x (aset-anext-list countdown idx tl aset))
           (> x 0)))  


(defthmd aset-anext-list-countdown-minus-1--thm
  (implies
   (and (<= x (ARR_SZ))
        (not (member-equal x (aset-anext-list countdown idx tl aset))))
   (not (member-equal x (aset-anext-list (1- countdown) idx tl aset)))))


(defthmd aset-anext-list-not-member-arr_sz-plus-1-countdown-ne-0--thm
  (implies
   (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list countdown idx tl aset)))
   (not (= countdown 0))))


(defthmd aset-anext-list-countdown--thm
  (implies
   (and (integerp countdown)
        (<= 0 countdown)
        (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list countdown idx tl aset))))
   (= (aset-anext-list countdown idx tl aset)
      (aset-anext-list (1+ countdown) idx tl aset)))
  :hints (("Goal" :cases ((>= idx (ARR_SZ)) (< idx (ARR_SZ))))))


(defthmd aset-anext-list-countdown-plus-m--thm
  (implies
   (and (integerp countdown)
        (<= 0 countdown) (integerp m) (<= 0 m)
        (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list countdown idx tl aset))))
   (= (aset-anext-list countdown idx tl aset)
      (aset-anext-list (+ countdown m) idx tl aset)))
  :hints (("Goal" :cases ((>= idx (ARR_SZ)) (< idx (ARR_SZ))))))


;; HERE???

(DEFTHMD ASET-ANEXT-LIST-COUNTDOWN-EQ-2-NO-ERR--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP IDX)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (INTEGERP TL)
        (< TL (ARR_SZ))
        (NOT (= IDX TL))
        (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1) (ASET-ANEXT-LIST 2 IDX TL ASET))))
   (EQUAL (AG IDX (AG 'ANEXT ASET)) TL))
 :INSTRUCTIONS
 (:PROMOTE
  (:CONTRAPOSE 8)
  (:DIVE 2)
  (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
  (:DIVE 2)
  (:CLAIM (< (AG IDX (AG 'ANEXT ASET)) (ARR_SZ)))
  (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
  (:DIVE 2)
  (:REWRITE ASET-ANEXT-LIST)
  :S :TOP :BASH))


(defthmd aset-anext-list-len-countdown--thm
  (implies
   (and (integerp countdown)
        (<= (len (aset-anext-list countdown idx tl aset)) countdown))
   (= (aset-anext-list countdown idx tl aset)
      (aset-anext-list (1+ countdown) idx tl aset)))
    :hints (("Goal" :cases ((>= idx (ARR_SZ)) (< idx (ARR_SZ))))))


(DEFTHMD ASET-ANEXT-LIST-LEN-COUNTDOWN-MINUS-1-AUX-1--THM
  (IMPLIES
   (AND (EQUAL (LEN (ASET-ANEXT-LIST 2 (AG IDX (AG 'ANEXT ASET)) TL ASET))
               0)
        (INTEGERP TL)
        (< TL (ARR_SZ)))
   (EQUAL (+ 1
             (LEN (ASET-ANEXT-LIST 1 (AG IDX (AG 'ANEXT ASET)) TL ASET)))
          1))
 :INSTRUCTIONS
 (:PROMOTE
  (:= (= (LEN (ASET-ANEXT-LIST 1 (AG IDX (AG 'ANEXT ASET)) TL ASET))
         0))
  (:CASESPLIT (<= (AG IDX (AG 'ANEXT ASET)) 0))
  :BASH
  (:CASESPLIT (<= (ARR_SZ) (AG IDX (AG 'ANEXT ASET))))
  :BASH
  (:CASESPLIT (= (AG IDX (AG 'ANEXT ASET)) TL))
  :BASH
  (:CLAIM (CONSP (ASET-ANEXT-LIST 2 (AG IDX (AG 'ANEXT ASET)) TL ASET))
          :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-CONSP--THM
                                           (COUNTDOWN 2)
                                           (IDX (AG IDX (AG 'ANEXT ASET)))))))
  (:CLAIM
   (> (LEN (ASET-ANEXT-LIST 2 (AG IDX (AG 'ANEXT ASET)) TL ASET))
      0)
   :HINTS
   (("Goal"
     :USE (:INSTANCE CONSP-LEN-GT-0--THM
                     (LST (ASET-ANEXT-LIST 2 (AG IDX (AG 'ANEXT ASET)) TL ASET))))))
  :BASH))


(defthmd aset-anext-list-len-countdown-minus-1--thm
  (implies (< (len (aset-anext-list countdown idx tl aset)) (1- countdown))
           (= (len (aset-anext-list countdown idx tl aset))
              (len (aset-anext-list (1- countdown) idx tl aset))))
  :hints (("Goal" :cases ((<= idx (ARR_SZ)) (> idx (ARR_SZ))))
          ("Subgoal *1/9.3"
           :use (:instance ASET-ANEXT-LIST-LEN-COUNTDOWN-MINUS-1-AUX-1--THM))))


;; Subgoal *1/10

(DEFTHMD ASET-ANEXT-LIST-APPEND-AUX-1--THM
  (IMPLIES
   (AND (INTEGERP COUNTDOWN)
        (< 0 COUNTDOWN)
        (ACL2-NUMBERP IDX)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (NOT (EQUAL IDX X))
        (EQUAL (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET))  TL ASET)
               (APPEND (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) X ASET)
                       (ASET-ANEXT-LIST (+ -1 COUNTDOWN) X TL ASET)))
        (ASETP ASET)
        (< TL (ARR_SZ))
        (NOT (EQUAL IDX TL))
        (NOT (EQUAL (+ (ARR_SZ) 1) IDX))
        (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                           (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) TL ASET)))
        (MEMBER-EQUAL X
                      (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) TL ASET)))
   (EQUAL (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) TL ASET)
          (APPEND (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) X ASET)
                  (ASET-ANEXT-LIST COUNTDOWN X TL ASET))))
  :INSTRUCTIONS
  (:PROMOTE
   (:CLAIM (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                              (APPEND (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) X ASET)
                                      (ASET-ANEXT-LIST (+ -1 COUNTDOWN) X TL ASET)))))
   (:CLAIM (AND (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                                   (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) X ASET)))
                (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                                   (ASET-ANEXT-LIST (+ -1 COUNTDOWN) X TL ASET))))
     :HINTS (("Goal"
              :USE (:INSTANCE ACL2::MEMBER-EQUAL-APPEND
                               (X (+ (ARR_SZ) 1))
                               (A (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) X ASET))
                               (B (ASET-ANEXT-LIST (+ -1 COUNTDOWN) X TL ASET))))))
   (:CASESPLIT (= X TL))
   (:DIVE 2 2)
   (:= NIL)
   :TOP :BASH
   (:CLAIM (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                              (ASET-ANEXT-LIST (+ -1 COUNTDOWN) X TL ASET))))
   (:CONTRAPOSE 18)
   (:DIVE 2)
   (:REWRITE ASET-ANEXT-LIST-COUNTDOWN--THM)
   (:DIVE 1)
   (:= COUNTDOWN)
   :TOP
   (:CONTRAPOSE 18)
   (:CLAIM (= (ASET-ANEXT-LIST (+ -1 COUNTDOWN) X TL ASET)
              (ASET-ANEXT-LIST COUNTDOWN X TL ASET))
           :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-COUNTDOWN--THM
                                            (COUNTDOWN (+ -1 COUNTDOWN))
                                            (IDX X)))))
   (:DIVE 2 2)
   (:= (ASET-ANEXT-LIST (+ -1 COUNTDOWN) X TL ASET))
   :TOP :BASH))


;; Subgoal *1/4

(DEFTHMD ASET-ANEXT-LIST-APPEND-AUX-2--THM
  (IMPLIES
   (AND (INTEGERP COUNTDOWN)
        (<= 0 COUNTDOWN)
        (NOT (EQUAL 0 COUNTDOWN))
        (INTEGERP X)
        (<= (ARR_SZ) X)
        TL (INTEGERP TL)
        (< TL (ARR_SZ))
        (ACL2-NUMBERP IDX)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (NOT (EQUAL IDX TL))
        (NOT (EQUAL (+ (ARR_SZ) 1) IDX))
        (NOT (MEMBER-EQUAL
              (+ (ARR_SZ) 1)
              (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) TL ASET)))
        (NOT (EQUAL X IDX)))
   (NOT (MEMBER-EQUAL
         X
         (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) TL ASET))))
  :INSTRUCTIONS
  (:PROMOTE
   (:CASESPLIT (= X (ARR_SZ)))
   (:PROVE :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-NOT-MEMBER-EQ-ARR_SZ--THM
                                            (COUNTDOWN (+ -1 COUNTDOWN))
                                            (IDX (AG IDX (AG 'ANEXT ASET)))))))
   (:CASESPLIT (= X (+ (ARR_SZ) 1)))
   :BASH
   (:PROVE :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-NOT-MEMBER-GT-ARR_SZ-PLUS-1--THM
                                            (COUNTDOWN (+ -1 COUNTDOWN))
                                            (IDX (AG IDX (AG 'ANEXT ASET)))))))))


(defthmd not-integerp-not-member-integer-listp--thm
  (implies
   (and (not (integerp x))
        (integer-listp lst))
   (not (member-equal x lst))))

;; Subgoal *1/3

(DEFTHMD ASET-ANEXT-LIST-APPEND-AUX-3--THM
  (IMPLIES
   (AND (INTEGERP COUNTDOWN)
        (<= 0 COUNTDOWN)
        (NOT (EQUAL 0 COUNTDOWN))
        X (NOT (INTEGERP X))
        (ASETP ASET)
        TL (INTEGERP TL)
        (< TL (ARR_SZ))
        (ACL2-NUMBERP IDX)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (NOT (EQUAL IDX TL))
        (NOT (EQUAL (+ (ARR_SZ) 1) IDX))
        (NOT (MEMBER-EQUAL
              (+ (ARR_SZ) 1)
              (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) TL ASET)))
        (NOT (EQUAL X IDX))
        (MEMBER-EQUAL X
                      (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) TL ASET)))
   (EQUAL (CONS IDX
                (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) TL ASET))
          (ASET-ANEXT-LIST COUNTDOWN X TL ASET)))
 :INSTRUCTIONS
  (:PROMOTE
  (:CLAIM (INTEGER-LISTP (ASET-ANEXT-LIST (+ -1 COUNTDOWN)
                                          (AG IDX (AG 'ANEXT ASET))
                                          TL ASET))
    :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-INTEGER-LISTP--THM
                                     (COUNTDOWN (+ -1 COUNTDOWN))
                                     (IDX (AG IDX (AG 'ANEXT ASET)))))))
  (:PROVE
   :HINTS (("Goal" :USE
            (:INSTANCE NOT-INTEGERP-NOT-MEMBER-INTEGER-LISTP--THM
                        (X X)
                        (LST (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) TL ASET))))))))


(defthmd aset-anext-list-append--thm
  (implies
   (and (asetp aset)
        (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list countdown idx tl aset)))
        (member-equal x (aset-anext-list countdown idx tl aset)))
   (= (aset-anext-list countdown idx tl aset)
      (append (aset-anext-list countdown idx x aset)
              (aset-anext-list countdown x tl aset))))
  :hints (("Subgoal *1/10" :use (:instance aset-anext-list-append-aux-1--thm))
          ("Subgoal *1/4" :use (:instance aset-anext-list-append-aux-2--thm))
          ("Subgoal *1/3" :use (:instance aset-anext-list-append-aux-3--thm))))


(defthmd aset-anext-list-member-x-member-ag-x-anext--thm
  (implies
   (and (asetp aset)
        (integerp x)
        (< 0 x)
        (< x (ARR_SZ))
        (member-equal x (aset-anext-list countdown idx tl aset))
        (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list countdown idx tl aset)))
        (not (= (ag x (ag 'anext aset)) tl)))
   (member-equal (ag x (ag 'anext aset)) (aset-anext-list countdown idx tl aset)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (= (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)
             (APPEND (ASET-ANEXT-LIST COUNTDOWN IDX X ASET)
                     (ASET-ANEXT-LIST COUNTDOWN X TL ASET)))
          :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-APPEND--THM))))
  (:DIVE 2)
  (:= (APPEND (ASET-ANEXT-LIST COUNTDOWN IDX X ASET)
              (ASET-ANEXT-LIST COUNTDOWN X TL ASET)))
  (:DIVE 2)
  (:CLAIM (INTEGERP COUNTDOWN))
  (:CLAIM (< 0 COUNTDOWN))
  (:CLAIM (INTEGERP TL))
  (:CLAIM (< TL (ARR_SZ)))
  (:CLAIM (NOT (= X TL)))
  (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
  (:DIVE 2)
  (:CLAIM (< 0 (+ -1 COUNTDOWN)))
  (:CLAIM (< (AG X (AG 'ANEXT ASET)) (ARR_SZ)))
  (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
  :S :TOP
  (:REWRITE ACL2::MEMBER-EQUAL-APPEND)
  :BASH))


(DEFTHMD ASET-ANEXT-LIST-MEMBER-X-NO-LOOP--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP X)
        (< 0 X)
        (< X (ARR_SZ))
        (MEMBER-EQUAL X (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))
        (NOT (= (AG X (AG 'ANEXT ASET)) TL))
	(NOT (MEMBER-EQUAL (+ (ARR_SZ) 1) (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))))
   (NOT (= (AG X (AG 'ANEXT ASET)) X)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (= (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)
             (APPEND (ASET-ANEXT-LIST COUNTDOWN IDX X ASET)
                     (ASET-ANEXT-LIST COUNTDOWN X TL ASET)))
          :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-APPEND--THM))))
  (:CLAIM (INTEGERP COUNTDOWN))
  (:CLAIM (< 0 COUNTDOWN))
  (:CLAIM (INTEGERP TL))
  (:CLAIM (< TL (ARR_SZ)))
  (:CLAIM (NOT (= X TL)))
  (:CLAIM (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                             (ASET-ANEXT-LIST COUNTDOWN X TL ASET))))
  (:PROVE :HINTS
	  (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-ANEXT-LOOP-MEMBER-ARR_SZ-PLUS-1--THM (IDX X)))))))


(defthm aset-anext-list-take-len-1-ne-ARR_SZ-plus-1--thm
  (not (member-equal (+ (ARR_SZ) 1)
                     (take (1- (len (aset-anext-list countdown idx tl aset)))
                           (aset-anext-list countdown idx tl aset)))))


(defthmd aset-anext-list-take-len-1-integerp--thm
  (implies
   (and (asetp aset)
        (integerp idx)
        (member-equal x
                      (take (1- (len (aset-anext-list countdown idx tl aset)))
                            (aset-anext-list countdown idx tl aset))))
   (integerp x)))


(defthmd aset-anext-list-take-len-1-gt-0--thm
  (implies (member-equal x
                         (take (1- (len (aset-anext-list countdown idx tl aset)))
                               (aset-anext-list countdown idx tl aset)))
           (> x 0)))


(defthmd aset-anext-list-take-len-1-lt-ARR_SZ--thm
  (implies
   (member-equal x
                 (take (1- (len (aset-anext-list countdown idx tl aset)))
                       (aset-anext-list countdown idx tl aset)))
   (< x (ARR_SZ))))


(defthm aset-anext-not-member-countdown-less--thm
  (implies
   (and (<= x (ARR_SZ))
        (integerp countdown)
        (<= n countdown)
        (not (member-equal x (aset-anext-list countdown idx tl aset))))
   (not (member-equal x (aset-anext-list n idx tl aset)))))

(defthm aset-anext-list-as-avals-irrelevant--thm
  (= (aset-anext-list countdown idx tl (as 'avals arr aset))
     (aset-anext-list countdown idx tl aset)))

(defthm aset-anext-list-as-free_lst-irrelevant--thm
  (= (aset-anext-list countdown idx tl (as 'free_lst v aset))
     (aset-anext-list countdown idx tl aset)))

(defthm aset-anext-list-as-used_lst-irrelevant--thm
  (= (aset-anext-list countdown idx tl (as 'used_lst v aset))
     (aset-anext-list countdown idx tl aset)))


(defthm aset-anext-list-not-member-idx-as-idx-irrelevant--thm
  (implies (not (member-equal idx (aset-anext-list countdown x tl aset)))
           (= (aset-anext-list countdown x tl (as 'anext (as idx y (ag 'anext aset)) aset))
              (aset-anext-list countdown x tl aset))))


(defthm aset-anext-list-not-member-idx-as-idx-2-irrelevant--thm
  (implies
   (and (not (member-equal idx (aset-anext-list countdown x tl aset)))
        (not (member-equal q (aset-anext-list countdown x tl aset))))
   (= (aset-anext-list countdown x tl
                       (as 'anext (as idx y (as q r (ag 'anext aset))) aset))
      (aset-anext-list countdown x tl aset))))


(defthmd aset-anext-list-not-member-idx-as-idx-3-irrelevant--thm
  (implies
   (and (not (member-equal idx (aset-anext-list countdown x tl aset)))
        (not (member-equal q (aset-anext-list countdown x tl aset)))
        (not (member-equal v (aset-anext-list countdown x tl aset))))
   (= (aset-anext-list countdown x tl
                                 (as 'anext (as idx y (as q r (as v w (ag 'anext aset)))) aset))
      (aset-anext-list countdown x tl aset))))


;; Subgoal *1/11

(DEFTHMD ASET-ANEXT-LIST-AG-CAR-LAST-AUX-1--THM
  (IMPLIES
   (AND (INTEGERP COUNTDOWN)
        (<= COUNTDOWN (ARR_SZ))
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (NOT (EQUAL IDX (AG IDX (AG 'ANEXT ASET))))
        (ASETP ASET)
        (< 0 COUNTDOWN)
        (INTEGERP IDX)
        (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                           (ASET-ANEXT-LIST COUNTDOWN IDX (AG IDX (AG 'ANEXT ASET)) ASET))))
   (EQUAL
    (AG (CAR (LAST (ASET-ANEXT-LIST COUNTDOWN IDX (AG IDX (AG 'ANEXT ASET)) ASET)))
        (AG 'ANEXT ASET))
    (AG IDX (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1 1 1)
  (:CLAIM (< (AG IDX (AG 'ANEXT ASET)) (ARR_SZ)))
  (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
  (:DIVE 2)
  (:REWRITE ASET-ANEXT-LIST)
  :S (:= NIL)
  :UP :UP
  :S :UP
  :S :TOP :BASH))

;; Subgoal *1/7

(DEFTHMD ASET-ANEXT-LIST-AG-CAR-LAST-AUX-2--THM
  (IMPLIES
   (AND (<= 2 (ARR_SZ))
        (INTEGERP TL)
        (< TL (ARR_SZ))
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (NOT (EQUAL IDX TL))
        (ASETP ASET)
        (INTEGERP IDX)
        (< 0 TL)
        (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1) (ASET-ANEXT-LIST 2 IDX TL ASET))))
   (EQUAL (AG (CAR (LAST (ASET-ANEXT-LIST 2 IDX TL ASET)))
              (AG 'ANEXT ASET))
          TL))
  :INSTRUCTIONS
  (:PROMOTE
   (:CLAIM
    (EQUAL (AG IDX (AG 'ANEXT ASET)) TL)
    :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-COUNTDOWN-EQ-2-NO-ERR--THM))))
   (:DIVE 1 1 1 1 3)
   (:= (AG IDX (AG 'ANEXT ASET)))
   :UP (:CLAIM (< IDX (ARR_SZ)))
   (:CLAIM (< (AG IDX (AG 'ANEXT ASET)) (ARR_SZ)))
   (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
   (:DIVE 2)
   (:REWRITE ASET-ANEXT-LIST)
   :S :UP :UP
   :S :UP :S :TOP :BASH))


(defthmd aset-anext-list-ag-car-last--thm
  (implies
   (and (asetp aset)
        (integerp countdown)
        (<= countdown (ARR_SZ))
        (< 1 countdown)
        (integerp idx)
        (< 0 idx)
        (< idx (ARR_SZ))
        (integerp tl)
        (< 0 tl)
        (< tl (ARR_SZ))
        (not (= idx tl))
        (not (member-equal (+ (ARR_SZ) 1)
                           (aset-anext-list countdown idx tl aset))))
   (= (ag (car (last (aset-anext-list countdown idx tl aset))) (ag 'anext aset)) tl))
  :hints (("Subgoal *1/11" :use (:instance aset-anext-list-ag-car-last-aux-1--thm))
          ("Subgoal *1/7" :use (:instance aset-anext-list-ag-car-last-aux-2--thm))))


(defthmd aset-anext-list-err-ag-car-last--thm
  (implies (member-equal (+ (ARR_SZ) 1)
                         (aset-anext-list countdown idx tl aset))
           (= (car (last (aset-anext-list countdown idx tl aset))) (+ (ARR_SZ) 1))))


(defthmd aset-anext-list-not-member-member--thm
  (implies
   (and (integerp xx)
        (< xx (arr_sz))
        (not (member-equal qq (aset-anext-list countdown ph xx aset)))
        (member-equal qq (aset-anext-list countdown ph pt aset)))
   (member-equal xx
                 (aset-anext-list countdown ph pt aset))))


(defthmd aset-anext-list-cd-ge-countdown--thm
  (implies
   (and (integerp countdown)
        (<= 0 countdown) (integerp cd) (<= countdown cd)
        (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list countdown idx tl aset))))
   (= (aset-anext-list cd idx tl aset)
      (aset-anext-list countdown idx tl aset))))


(defthmd aset-anext-list-not-member-arr_sz-plus-1-len-plus-1-countdown-eq-0--thm
  (implies
   (and (asetp aset)
        (<= 0 (ARR_SZ))
        (integerp idx)
        (not (= idx tl))
        (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list 0 idx tl aset))))
   (not (member-equal (+ (ARR_SZ) 1)
                      (aset-anext-list (1+ (len (aset-anext-list 0 idx tl aset))) idx tl aset))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CONTRAPOSE 5)
  (:DIVE 2)
  (:REWRITE ASET-ANEXT-LIST)
  :S (:= (LIST (+ (ARR_SZ) 1)))
  :TOP (:CONTRAPOSE 5)
  :BASH))

(defthmd aset-anext-list-not-member-arr_sz-plus-1-len-plus-1--thm
  (implies
   (and (asetp aset)
        (integerp countdown)
        (<= 0 countdown)
        (<= countdown (ARR_SZ))
        (integerp idx) (not (= idx tl))
        ;; can be gotten with aset-anext-list-not-member-arr_sz-plus-1-len-lt-countdown--thm
        ;; (< (len (aset-anext-list countdown idx tl aset)) countdown)  
        (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list countdown idx tl aset))))
   (not (member-equal (+ (ARR_SZ) 1)
                      (aset-anext-list (1+ (len (aset-anext-list countdown idx tl aset))) idx tl aset))))
  :hints (("Goal" :cases ((= countdown 0) (< 0 countdown)))
          ("Subgoal 2"
           :use (:instance aset-anext-list-not-member-arr_sz-plus-1-len-plus-1-countdown-eq-0--thm))))


;; Subgoal *1/4.5

(DEFTHMD ASET-ANEXT-LIST-APPEND-0-AUX-1--THM
  (IMPLIES
   (AND (INTEGERP COUNT1)
        (<= 0 COUNT1)
        (NOT (EQUAL 0 COUNT1))
        (< IDX (ARR_SZ))
        (ASETP ASET)
        (INTEGERP COUNT2)
        (<= 0 COUNT2)
        (INTEGERP LC1)
        (<= 0 LC1)
        (<= LC1 COUNT1)
        (INTEGERP LC2)
        (<= 0 LC2)
        (<= LC2 COUNT2)
        (INTEGERP COUNTDOWN)
        (<= 0 COUNTDOWN)
        (< (+ LC1 LC2) (+ 2 COUNTDOWN))
        (INTEGERP IDX)
        (INTEGERP TL)
        (< 0 TL)
        (< TL (ARR_SZ))
        (NOT (EQUAL 0 COUNTDOWN))
        (< 0 IDX)
        (NOT (EQUAL IDX TL))
        (CONS IDX
              (ASET-ANEXT-LIST (+ -1 COUNTDOWN)
                               (AG IDX (AG 'ANEXT ASET))
                               TL ASET))
        (NOT (EQUAL 0 LC1))
        (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1) (ASET-ANEXT-LIST LC2 IDX TL ASET))))
   (EQUAL (CONS IDX
                (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) TL ASET))
          (ASET-ANEXT-LIST COUNT2 IDX TL ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (<= LC2 COUNTDOWN))
  (:CLAIM (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                             (ASET-ANEXT-LIST LC2 IDX TL ASET))))
  (:CONTRAPOSE 28)
  (:DIVE 2)
  (:CLAIM (= (ASET-ANEXT-LIST COUNT2 IDX TL ASET)
             (ASET-ANEXT-LIST LC2 IDX TL ASET))
    :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-CD-GE-COUNTDOWN--THM
                                     (CD COUNT2)
                                     (COUNTDOWN LC2)))))
  (:= (ASET-ANEXT-LIST COUNT2 IDX TL ASET))
  :TOP (:CONTRAPOSE 28)
  (:CASESPLIT (<= COUNT2 COUNTDOWN))
  (:DIVE 2)
  (:CLAIM (= (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)
             (ASET-ANEXT-LIST COUNT2 IDX TL ASET))
   :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-CD-GE-COUNTDOWN--THM
                                    (CD COUNTDOWN)
                                    (COUNTDOWN COUNT2)))))
  (:= (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))
  (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
  :TOP :BASH (:DIVE 2)
  (:= (ASET-ANEXT-LIST LC2 IDX TL ASET))
  (:CLAIM (= (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)
             (ASET-ANEXT-LIST LC2 IDX TL ASET))
    :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-CD-GE-COUNTDOWN--THM
                                     (CD COUNTDOWN)
                                     (COUNTDOWN LC2)))))
  (:= (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))
  (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
  :TOP :BASH))


(defthmd aset-anext-list-append-0--thm
  (implies
   (and (asetp aset)
        (integerp count1) (<= 0 count1)
        (integerp count2)
        (integerp lc1) (<= 0 lc1) (<= lc1 count1)
        (integerp lc2) (<= 0 lc2) (<= lc2 count2)
        (integerp countdown) (<= 0 countdown)
        (< (+ lc1 lc2) (+ countdown 2))
        (< 0 idx)
        (integerp tl) (< 0 tl) (< tl (ARR_SZ))
        (integerp x)
        (< x (ARR_SZ))
        (member-equal x (aset-anext-list countdown idx tl aset))
        (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list lc1 idx x aset)))
        (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list lc2 x tl aset))))
   (= (aset-anext-list countdown idx tl aset)
      (append (aset-anext-list count1 idx x aset)
              (aset-anext-list count2 x tl aset))))
 :hints (("Subgoal *1/4.5" :use (:instance aset-anext-list-append-0-aux-1--thm))))


;; The result we want...

(DEFTHMD ASET-ANEXT-LIST-APPEND-1--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (+ (LEN (ASET-ANEXT-LIST (ARR_SZ) IDX X ASET))
              (LEN (ASET-ANEXT-LIST (ARR_SZ) X TL ASET)))
           (ARR_SZ))
        (INTEGERP IDX)
        (< 0 TL)
        (INTEGERP X)
        (< X (ARR_SZ))
        (MEMBER-EQUAL X (ASET-ANEXT-LIST (ARR_SZ) IDX TL ASET))
        (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                           (ASET-ANEXT-LIST (ARR_SZ) IDX X ASET)))
        (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                           (ASET-ANEXT-LIST (ARR_SZ) X TL ASET))))
   (= (ASET-ANEXT-LIST (ARR_SZ) IDX TL ASET)
      (APPEND (ASET-ANEXT-LIST (ARR_SZ) IDX X ASET)
              (ASET-ANEXT-LIST (ARR_SZ) X TL ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (< (+ (1+ (LEN (ASET-ANEXT-LIST (ARR_SZ) IDX X ASET)))
                (1+ (LEN (ASET-ANEXT-LIST (ARR_SZ) X TL ASET))))
             (+ (ARR_SZ) 2)))
  (:CLAIM
   (NOT (MEMBER-EQUAL
         (+ (ARR_SZ) 1)
         (ASET-ANEXT-LIST (+ 1 (LEN (ASET-ANEXT-LIST (ARR_SZ) IDX X ASET)))
                          IDX X ASET)))
   :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-NOT-MEMBER-ARR_SZ-PLUS-1-LEN-PLUS-1--THM
                                    (COUNTDOWN (ARR_SZ))
                                    (TL X)))))
  (:CLAIM
   (NOT (MEMBER-EQUAL
         (+ (ARR_SZ) 1)
         (ASET-ANEXT-LIST (+ 1 (LEN (ASET-ANEXT-LIST (ARR_SZ) X TL ASET)))
                          X TL ASET)))
   :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-NOT-MEMBER-ARR_SZ-PLUS-1-LEN-PLUS-1--THM
                                    (COUNTDOWN (ARR_SZ))
                                    (IDX X)))))
  (:CLAIM (INTEGERP (+ 1 (LEN (ASET-ANEXT-LIST (ARR_SZ) IDX X ASET)))))
  (:CLAIM (<= 0 (+ 1 (LEN (ASET-ANEXT-LIST (ARR_SZ) IDX X ASET)))))
  (:CLAIM (<= (+ 1 (LEN (ASET-ANEXT-LIST (ARR_SZ) IDX X ASET)))
              (ARR_SZ)))
  (:CLAIM (INTEGERP (+ 1 (LEN (ASET-ANEXT-LIST (ARR_SZ) X TL ASET)))))
  (:CLAIM (<= 0 (+ 1 (LEN (ASET-ANEXT-LIST (ARR_SZ) X TL ASET)))))
  (:CLAIM (<= (+ 1 (LEN (ASET-ANEXT-LIST (ARR_SZ) X TL ASET)))
              (ARR_SZ)))
  (:PROVE :HINTS
   (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-APPEND-0--THM
                             (LC1 (+ 1 (LEN (ASET-ANEXT-LIST (ARR_SZ) IDX X ASET))))
                             (LC2 (+ 1 (LEN (ASET-ANEXT-LIST (ARR_SZ) X TL ASET))))
                             (COUNT1 (ARR_SZ))
                             (COUNT2 (ARR_SZ))
                             (COUNTDOWN (ARR_SZ))))))))


(defthmd aset-anext-list-ag-tl-anext--thm
  (implies
   (and (asetp aset)
        (integerp countdown)
        (<= 0 countdown)
        (integerp idx)
        (< 0 idx)
        (< idx (ARR_SZ))
        (integerp tl)
        (< tl (ARR_SZ))
        (no-duplicatesp-equal (append (aset-anext-list countdown idx tl aset)
                                            (list tl) (list (ag tl (ag 'anext aset)))))
        (not (member-equal (+ (ARR_SZ) 1) (aset-anext-list countdown idx tl aset))))
   (= (aset-anext-list (1+ countdown) idx (ag tl (ag 'anext aset)) aset)
      (append (aset-anext-list countdown idx tl aset) (list tl)))))


(DEFTHMD ASET-ANEXT-LIST-AG-IDX-ANEXT-IS-CDR--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP COUNTDOWN)
        (<= 0 COUNTDOWN)
        (INTEGERP IDX)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (INTEGERP TL)
        (< TL (ARR_SZ))
        (NOT (NULL (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)))
        (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                           (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))))
   (= (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET)) TL ASET)
      (CDR (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))))
  :INSTRUCTIONS
  (:PROMOTE
   (:CASESPLIT (= 0 COUNTDOWN))
   :BASH (:CLAIM (< 0 COUNTDOWN))
   (:CLAIM (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                              (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))))
   (:CONTRAPOSE 13)
   (:DIVE 2)
   (:CLAIM (NOT (= IDX TL)))
   (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
   :TOP (:CONTRAPOSE 13)
   (:CLAIM (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                              (ASET-ANEXT-LIST (+ -1 COUNTDOWN) (AG IDX (AG 'ANEXT ASET)) TL ASET))))
   (:DIVE 2 1)
   (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
   :UP :S
   (:REWRITE ASET-ANEXT-LIST-COUNTDOWN--THM)
   (:DIVE 1)
   (:= COUNTDOWN)
   :TOP :BASH))


(DEFTHMD ASET-ANEXT-LIST-SHIFT-ANEXT-0--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP COUNTDOWN)
        (INTEGERP IDX)
        (< 0 TL)
        (NO-DUPLICATESP-EQUAL
          (APPEND (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET)) TL ASET)
                  (LIST TL)
                  (LIST (AG TL (AG 'ANEXT ASET)))))
        (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                           (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)))
        (NOT (NULL (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))))
  (= (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET))
                      (AG TL (AG 'ANEXT ASET))
                      ASET)
     (APPEND (CDR (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))
             (LIST TL))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CASESPLIT (= 0 COUNTDOWN))
  :BASH (:CLAIM (< 0 COUNTDOWN))
  (:DIVE 2 1)
  (:CLAIM (= (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET)) TL ASET)
             (CDR (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)))
    :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-AG-IDX-ANEXT-IS-CDR--THM))))
  (:= (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET))
                       TL ASET))
  :UP
  (:CLAIM (= (ASET-ANEXT-LIST (1+ COUNTDOWN)
                              (AG IDX (AG 'ANEXT ASET))
                              (AG TL (AG 'ANEXT ASET))
                              ASET)
             (APPEND (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET))
                                      TL ASET)
                     (LIST TL)))
          :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-AG-TL-ANEXT--THM
                                          (IDX (AG IDX (AG 'ANEXT ASET)))))))
  (:= (ASET-ANEXT-LIST (+ 1 COUNTDOWN)
                       (AG IDX (AG 'ANEXT ASET))
                       (AG TL (AG 'ANEXT ASET))
                       ASET))
  :UP (:DIVE 1)
  (:CLAIM
      (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                         (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET))
                                          (AG TL (AG 'ANEXT ASET))
                                          ASET))))
  (:REWRITE ASET-ANEXT-LIST-COUNTDOWN--THM)
  :TOP :BASH))


(DEFTHMD ASET-ANEXT-LIST-SHIFT-ANEXT--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP IDX)
        (< 0 TL)
        (NO-DUPLICATESP-EQUAL (APPEND (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET)) TL ASET)
                                      (LIST TL)
                                      (LIST (AG TL (AG 'ANEXT ASET)))))
        (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                           (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)))
        (NOT (NULL (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))))
   (= (APPEND (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)
              (LIST TL))
      (APPEND (LIST IDX)
              (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET))
                                         (AG TL (AG 'ANEXT ASET))
                                         ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (= (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET))
                              (AG TL (AG 'ANEXT ASET)) ASET)
             (APPEND (CDR (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))
                     (LIST TL)))
    :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-SHIFT-ANEXT-0--THM))))
  (:DIVE 2 2)
  (:= (APPEND (CDR (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))
              (LIST TL)))
  :UP
  (:= (APPEND (APPEND (LIST IDX)
                      (CDR (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)))
              (LIST TL)))
  (:DIVE 1)
  (:CLAIM (NOT (= IDX TL)))
  (:CLAIM (= (CAR (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))
             IDX)
    :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-CAR--THM))))
  (:= (CONS IDX
            (CDR (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))))
  (:DIVE 1)
  (:= (CAR (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)))
  :UP
  (:= (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))
  :TOP :BASH))


(DEFTHMD ASET-ANEXT-LIST-SHIFT-ANEXT-LEN--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< 0 TL)
        (INTEGERP IDX)
        (NO-DUPLICATESP-EQUAL (APPEND (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET)) TL ASET)
                                      (LIST TL)
                                      (LIST (AG TL (AG 'ANEXT ASET)))))
        (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                           (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)))
        (NOT (NULL (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))))
   (= (LEN (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET)) (AG TL (AG 'ANEXT ASET)) ASET))
      (LEN (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (= (APPEND (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)
                     (LIST TL))
             (APPEND (LIST IDX)
                     (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET))
                                                (AG TL (AG 'ANEXT ASET))
                                                ASET)))
    :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-SHIFT-ANEXT--THM))))
  (:CLAIM (= (LEN (APPEND (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)
                          (LIST TL)))
             (LEN (APPEND (LIST IDX)
                          (ASET-ANEXT-LIST COUNTDOWN
                                           (AG IDX (AG 'ANEXT ASET))
                                           (AG TL (AG 'ANEXT ASET))
                                           ASET)))))
  :BASH))


(DEFTHMD ASET-ANEXT-LIST-OPENER-APPEND--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP COUNTDOWN)
        (< 0 COUNTDOWN)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (INTEGERP TL)
        (< TL (ARR_SZ))
        (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                           (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)))
        (NOT (= IDX TL)))
   (= (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)
      (APPEND (LIST IDX)
              (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET)) TL ASET))))
  :INSTRUCTIONS
  (:PROMOTE
   (:CASESPLIT (= TL (AG IDX (AG 'ANEXT ASET))))
   (:DIVE 1 3)
   (:= (AG IDX (AG 'ANEXT ASET)))
   :UP
   (:CLAIM (< (AG IDX (AG 'ANEXT ASET)) (ARR_SZ)))
   (:REWRITE ASET-ANEXT-LIST)
   :S :S :UP :S :BASH (:DIVE 1)
   (:REWRITE ASET-ANEXT-LIST-COUNTDOWN--THM)
   (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
   (:DIVE 2 1)
   (:= COUNTDOWN)
   :TOP :BASH))


(DEFTHMD ASET-ANEXT-LIST-OPENER-APPEND-NOT-MEMBER-ARR_SZ-PLUS-1--THM
  (IMPLIES
   (AND (ASETP ASET)
        (INTEGERP COUNTDOWN)
        (< 0 COUNTDOWN)
        (< 0 IDX)
        (< IDX (ARR_SZ))
        (INTEGERP TL)
        (< TL (ARR_SZ))
        (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                           (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)))
        (NOT (= IDX TL)))
   (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                     (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET)) TL ASET))))
  :INSTRUCTIONS
  (:PROMOTE
  (:CLAIM (= (ASET-ANEXT-LIST COUNTDOWN IDX TL ASET)
             (APPEND (LIST IDX)
                     (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET)) TL ASET)))
    :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-OPENER-APPEND--THM))))
  (:PROVE :HINTS
          (("Goal" :USE (:INSTANCE ACL2::MEMBER-EQUAL-APPEND
                                    (X (+ (ARR_SZ) 1))
                                    (A (LIST IDX))
                                    (B (ASET-ANEXT-LIST COUNTDOWN (AG IDX (AG 'ANEXT ASET)) TL ASET))))))))


(defun aset-free-list (aset)
  (cond ((<= (ag 'free_lst aset) 0) nil)
        ((<= (ARR_SZ) (free_head aset)) nil)
        ((<= (ARR_SZ) (ag 'free_lst aset)) nil)
        (t (append (aset-anext-list (ARR_SZ) (free_head aset) (ag 'free_lst aset) aset)
                    (list (ag 'free_lst aset))))))


(defmacro no-dups-anext (aset)
  `(no-duplicatesp-equal (append (aset-used-list ,aset)
                                 (aset-free-list ,aset)
                                 (list (ARR_SZ))
                                 (list (+ (ARR_SZ) 1)))))


(defthm aset-free-list-integer-listp--thm
  (implies (asetp aset)
           (integer-listp (aset-free-list aset))))


(defthm aset-free-list-head-eq-tail--thm
  (implies
   (and (< 0 (free_head aset))
        (< (free_head aset) (ARR_SZ))
        (= (free_head aset) (ag 'free_lst aset)))
   (= (aset-free-list aset) (list (ag 'free_lst aset)))))


(DEFTHMD ASET-FREE-LIST-LEN-AUX-1--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (AG 'FREE_LST ASET) (ARR_SZ)))
   (<= (+ 1
          (LEN (ASET-ANEXT-LIST (ARR_SZ) (FREE_HEAD ASET) (AG 'FREE_LST ASET) ASET)))
       (+ (ARR_SZ) 2)))
  :INSTRUCTIONS
  (:PROMOTE
  (:CLAIM (<= (LEN (ASET-ANEXT-LIST (ARR_SZ) (FREE_HEAD ASET) (AG 'FREE_LST ASET) ASET))
              (1+ (ARR_SZ)))
    :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-LEN--THM
                                     (COUNTDOWN (ARR_SZ))
                                     (IDX (FREE_HEAD ASET))
                                     (TL (AG 'FREE_LST ASET))))))
  :BASH))

(defthm aset-free-list-len--thm
  (implies (asetp aset)
           (<= (len (aset-free-list aset)) (+ (ARR_SZ) 2)))
  :hints (("Subgoal 2" :use (:instance aset-free-list-len-aux-1--thm))))


(defthmd aset-free-list-opener--thm
  (implies
   (and (< (free_head aset) (ARR_SZ))
        (< 0 (ag 'free_lst aset))
        (< (ag 'free_lst aset) (ARR_SZ)))
   (= (aset-free-list aset)
      (append (aset-anext-list (ARR_SZ) (free_head aset) (ag 'free_lst aset)  aset)
              (list (ag 'free_lst aset))))))


;; Subgoal 2.2''

(DEFTHMD ASET-FREE-LIST-FREE_HEAD-MEMBER-AUX-1--THM
  (IMPLIES
   (AND (ASETP ASET)
        (EQUAL (AG 1 (AG 'ANEXT ASET)) 0)
        (EQUAL (AG 'FREE_LST ASET) 1))
   (< 2 (AG 'USED_LST ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (> (AG 1 (AG 'ANEXT ASET)) 0))
  :BASH))

(defthm aset-free-list-free_head-member--thm
  (implies
   (and (asetp aset)
        (< (ag 'free_lst aset) (ARR_SZ)))
   (member-equal (free_head aset) (aset-free-list aset)))
  :hints (("Goal" :cases ((not (= (free_head aset) (ag 'free_lst aset)))
                          (= (free_head aset) (ag 'free_lst aset)))
                  :in-theory (e/d (free_head) ()))
          ("Subgoal 2.2" :use (:instance aset-free-list-free_head-member-aux-1--thm))))


(defthm aset-free-list-car--thm
  (implies
   (and (asetp aset)
        (< (ag 'free_lst aset) (ARR_SZ)))
   (= (car (aset-free-list aset)) (free_head aset)))
  :hints (("Goal" :cases ((not (= (free_head aset) (ag 'free_lst aset)))
                          (= (free_head aset) (ag 'free_lst aset)))
                  :in-theory (e/d (free_head) ()))
          ("Subgoal 2.2" :use (:instance aset-free-list-free_head-member-aux-1--thm))))


(defthm aset-free-list-consp--thm
  (implies  
   (and (< 0 (free_head aset))
        (< (free_head aset) (ARR_SZ))
        (< 0 (ag 'free_lst aset))
        (< (ag 'free_lst aset) (ARR_SZ)))
   (consp (aset-free-list aset))))


(defthmd aset-free-list-not-consp--thm
  (implies (consp (aset-free-list aset))
           (or (<= (ARR_SZ) (free_head aset))
               (<= 0 (ag 'free_lst aset))
               (<= (ARR_SZ) (ag 'free_lst aset)))))


(defthmd aset-free-list-null--thm
  (implies
   (and (asetp aset)
        (or (and (= (free_head aset) (ARR_SZ))
                 (= (ag 'free_lst aset) (ARR_SZ)))
            (and (not (= (free_head aset) (ARR_SZ)))
                 (not (= (ag 'free_lst aset) (ARR_SZ)))))
        (null (aset-free-list aset)))
   (= (free_head aset) (ARR_SZ)))
 :hints (("Goal" :in-theory (e/d (free_head) ()))))


(defthm aset-free-list-as-avals-irrelevant--thm
  (= (aset-free-list (as 'avals arr aset))
     (aset-free-list aset))
 :hints (("Goal" :in-theory (e/d (free_head) ()))))

(defthm aset-free-list-as-used_lst-irrelevant--thm
  (= (aset-free-list (as 'used_lst v aset))
     (aset-free-list aset))
 :hints (("Goal" :in-theory (e/d (free_head) ()))))


(defthm aset-free-list-not-member-idx-as-idx-irrelevant--thm
  (implies
   (and (asetp aset)  
        (not (member-equal idx (aset-free-list aset))))
   (= (aset-free-list (as 'anext (as idx y (ag 'anext aset)) aset))
      (aset-free-list aset)))
 :hints (("Goal" :in-theory (e/d (free_head) ()))))


(defun aset-used-list (aset)
  (cond ((<= (ag 'used_lst aset) 0) nil)
        ((<= (ARR_SZ) (used_head aset)) nil)
        ((<= (ARR_SZ) (ag 'used_lst aset)) nil)
        (t (append (aset-anext-list (ARR_SZ) (used_head aset) (ag 'used_lst aset) aset)
                   (list (ag 'used_lst aset))))))


(defthm aset-used-list-integer-listp--thm
  (implies (asetp aset)
           (integer-listp (aset-used-list aset))))


(defthm aset-used-list-head-eq-tail--thm
  (implies
   (and (< 0 (used_head aset))
        (< (used_head aset) (ARR_SZ))
        (= (used_head aset) (ag 'used_lst aset)))
   (= (aset-used-list aset) (list (ag 'used_lst aset)))))


(DEFTHMD ASET-USED-LIST-LEN-AUX-1--THM
  (IMPLIES (< (AG 'USED_LST ASET) (ARR_SZ))
           (<= (+ 1
                  (LEN (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET)))
               (+ (ARR_SZ) 2)))
  :INSTRUCTIONS
  (:PROMOTE
  (:CLAIM (<= (LEN (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET))
              (1+ (ARR_SZ)))
          :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-LEN--THM
                                           (COUNTDOWN (ARR_SZ))
                                           (IDX (USED_HEAD ASET))
                                           (TL (AG 'USED_LST ASET))))))
  :BASH))

(defthm aset-used-list-len--thm
  (implies (asetp aset)
           (<= (len (aset-used-list aset)) (+ (ARR_SZ) 2)))
  :hints (("Subgoal 2" :use (:instance aset-used-list-len-aux-1--thm))))


(defthmd aset-used-list-opener--thm
  (implies
   (and (< (used_head aset) (ARR_SZ))
        (< 0 (ag 'used_lst aset))
        (< (ag 'used_lst aset) (ARR_SZ)))
   (= (aset-used-list aset)
      (append (aset-anext-list (ARR_SZ) (used_head aset) (ag 'used_lst aset) aset)
              (list (ag 'used_lst aset))))))


;; Subgoal 2.2''

(DEFTHMD ASET-USED-LIST-USED_HEAD-MEMBER-AUX-1--THM
  (IMPLIES
   (AND (ASETP ASET)
        (EQUAL (AG 1 (AG 'ANEXT ASET)) 0)
        (EQUAL (AG 'USED_LST ASET) 1))
   (< 2 (AG 'USED_LST ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (> (AG 1 (AG 'ANEXT ASET)) 0))
  :BASH))

(defthm aset-used-list-used_head-member--thm
  (implies
   (and (asetp aset)
        (< (ag 'used_lst aset) (ARR_SZ)))
   (member-equal (used_head aset) (aset-used-list aset)))
  :hints (("Goal" :cases ((not (= (used_head aset) (ag 'used_lst aset)))
                          (= (used_head aset) (ag 'used_lst aset)))
                  :in-theory (e/d (used_head) ()))
          ("Subgoal 2.2" :use (:instance aset-used-list-used_head-member-aux-1--thm))))

  
(defthmd aset-used-list-car--thm
  (implies
   (and (asetp aset)
        (< (ag 'used_lst aset) (ARR_SZ)))
   (= (car (aset-used-list aset)) (used_head aset)))
  :hints (("Goal" :cases ((not (= (used_head aset) (ag 'used_lst aset)))
                          (= (used_head aset) (ag 'used_lst aset)))
                  :in-theory (e/d (used_head) ()))
          ("Subgoal 2.2" :use (:instance aset-used-list-used_head-member-aux-1--thm))))
          

(defthm aset-used-list-consp--thm
  (implies  
   (and (< (used_head aset) (ARR_SZ))
        (< 0 (ag 'used_lst aset))
        (< (ag 'used_lst aset) (ARR_SZ)))
   (consp (aset-used-list aset))))


(defthmd aset-used-list-not-consp--thm
  (implies  
   (consp (aset-used-list aset))
   (or (<= (ARR_SZ) (used_head aset))
       (<= 0 (ag 'used_lst aset))
       (<= (ARR_SZ) (ag 'used_lst aset)))))


(defthmd aset-used-list-null--thm
  (implies
   (and (asetp aset)
        (null (aset-used-list aset)))
   (= (used_head aset) (ARR_SZ)))
 :hints (("Goal" :in-theory (e/d (used_head) ()))))


(defthm aset-used-list-as-avals-irrelevant--thm
    (= (aset-used-list (as 'avals arr aset))
       (aset-used-list aset))
 :hints (("Goal" :in-theory (e/d (used_head) ()))))

(defthm aset-used-list-as-free_lst-irrelevant--thm
    (= (aset-used-list (as 'free_lst v aset))
       (aset-used-list aset))
 :hints (("Goal" :in-theory (e/d (used_head) ()))))


(defthmd not-member-append--thm
  (implies (not (member-equal x (append a b)))
           (not (member-equal x a))))


(DEFTHMD ASET-USED-LIST-MEMBER-X-APPEND--THM
  (IMPLIES
   (AND (ASETP ASET)
        (ASET-USED-TO-FREE-PRECONDITIONP ASET)
        (NO-DUPLICATESP-EQUAL (APPEND (ASET-USED-LIST ASET)
                                      (ASET-FREE-LIST ASET)
                                      (LIST (ARR_SZ))
                                      (LIST (+ (ARR_SZ) 1))))
        (INTEGERP X)
        (< 0 X)
        (< X (ARR_SZ))
        (INTEGERP (AG X (AG 'ANEXT ASET)))
        (< 0 (AG X (AG 'ANEXT ASET)))
        (< (AG X (AG 'ANEXT ASET)) (ARR_SZ))
        (MEMBER-EQUAL X (ASET-USED-LIST ASET))
        (NOT (= X (AG 'USED_LST ASET))))
   (= (ASET-USED-LIST ASET)
      (APPEND (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) X ASET)
              (LIST X)
              (ASET-ANEXT-LIST (ARR_SZ) (AG X (AG 'ANEXT ASET)) (USED_HEAD ASET) ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (< 0 (USED_HEAD ASET)))
  (:CLAIM (< 0 (AG 'USED_LST ASET)))
  (:CLAIM (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                             (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET))))
  (:CLAIM (NO-DUPLICATESP-EQUAL (ASET-USED-LIST ASET)))
  (:CLAIM (NOT (= (USED_HEAD ASET) (AG 'USED_LST ASET))))
  (:CLAIM (= (ASET-USED-LIST ASET) (ASET-USED-LIST ASET)))
  (:CONTRAPOSE 25)
  (:DIVE 1 2)
  (:REWRITE ASET-USED-LIST-OPENER--THM)
  (:DIVE 1)
  (:REWRITE ASET-ANEXT-LIST-COUNTDOWN--THM)
  (:CLAIM (INTEGERP (AG 'USED_LST ASET)))
  (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
  (:DIVE 2 1)
  (:= (ARR_SZ))
  :UP :UP
  (:= (APPEND (LIST (USED_HEAD ASET))
              (ASET-ANEXT-LIST (ARR_SZ)
                               (AG (USED_HEAD ASET)
                                   (AG 'ANEXT ASET))
                               (AG 'USED_LST ASET)
                               ASET)))
  :TOP (:CONTRAPOSE 25)
  (:CLAIM (NO-DUPLICATESP-EQUAL (ASET-USED-LIST ASET)))
  (:CONTRAPOSE 27)
  (:DIVE 1 1)
  (:= (APPEND (APPEND (LIST (USED_HEAD ASET))
                      (ASET-ANEXT-LIST (ARR_SZ)
                                       (AG (USED_HEAD ASET)
                                           (AG 'ANEXT ASET))
                                       (AG 'USED_LST ASET)
                                       ASET))
              (LIST (AG 'USED_LST ASET))))
  (:DIVE 1 1 1)
  (:= (AG (AG 'USED_LST ASET)
          (AG 'ANEXT ASET)))
  :TOP (:CONTRAPOSE 27)
  (:CLAIM
   (NO-DUPLICATESP-EQUAL (APPEND (ASET-ANEXT-LIST (ARR_SZ)
                                                  (AG (USED_HEAD ASET)
                                                      (AG 'ANEXT ASET))
                                                  (AG 'USED_LST ASET)
                                                  ASET)
                                 (LIST (AG 'USED_LST ASET))
                                 (LIST (AG (AG 'USED_LST ASET)
                                           (AG 'ANEXT ASET))))))
  (:CLAIM (= (APPEND (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET)
                     (LIST (AG 'USED_LST ASET)))
             (APPEND (LIST (USED_HEAD ASET))
                     (ASET-ANEXT-LIST (ARR_SZ)
                                      (AG (USED_HEAD ASET)
                                          (AG 'ANEXT ASET))
                                      (AG (AG 'USED_LST ASET)
                                          (AG 'ANEXT ASET))
                                      ASET)))
    :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-SHIFT-ANEXT--THM
                                     (COUNTDOWN (ARR_SZ))
                                     (IDX (USED_HEAD ASET))
                                     (TL (AG 'USED_LST ASET))))))
  (:CASESPLIT (= (USED_HEAD ASET) X))
  (:CONTRAPOSE 29)
  (:DIVE 1 2 2 2 1)
  (:= X)
  :UP :UP (:DIVE 3)
  (:= (USED_HEAD ASET))
  (:= X)
  :UP :UP (:DIVE 1 1)
  (:= X)
  :TOP (:CONTRAPOSE 29)
  (:CLAIM (NO-DUPLICATESP-EQUAL (APPEND (LIST X)
                                        (ASET-ANEXT-LIST (ARR_SZ) (AG X (AG 'ANEXT ASET)) X ASET))))
  (:CLAIM (NO-DUPLICATESP-EQUAL (APPEND (ASET-ANEXT-LIST (ARR_SZ) (AG X (AG 'ANEXT ASET)) X ASET)
                                        (LIST X))))
  (:DIVE 2 2 1 1)
  (:= (USED_HEAD ASET))
  :UP :UP (:DIVE 2 2 1)
  (:= (USED_HEAD ASET))
  :UP :UP :UP :UP (:DIVE 1 3)
  (:= (USED_HEAD ASET))
  :UP (:REWRITE ASET-ANEXT-LIST)
  :S :UP
  (:= (APPEND (LIST (USED_HEAD ASET))
              (ASET-ANEXT-LIST (ARR_SZ)
                               (AG (USED_HEAD ASET)
                                   (AG 'ANEXT ASET))
                               (USED_HEAD ASET)
                               ASET)))
  :TOP :BASH
  (:CLAIM (= (MEMBER-EQUAL X (ASET-USED-LIST ASET)) (MEMBER-EQUAL X (ASET-USED-LIST ASET))))
  (:CONTRAPOSE 31)
  (:DIVE 1 2 2)
  (:REWRITE ASET-USED-LIST-OPENER--THM)
  :TOP (:CONTRAPOSE 31)
  (:CLAIM (MEMBER-EQUAL X
                        (APPEND (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET)
                                (LIST (AG 'USED_LST ASET)))))
  (:CLAIM (MEMBER-EQUAL X
                        (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET)))
  (:CLAIM (= (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET)
             (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET)))
  (:CONTRAPOSE 34)
  (:DIVE 1 2)
  (:REWRITE ASET-ANEXT-LIST-APPEND--THM)
  :TOP (:CONTRAPOSE 34)
  (:CLAIM
   (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                      (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET))))
  (:CONTRAPOSE 35)
  (:DIVE 2)
  (:= (APPEND (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) X ASET)
              (ASET-ANEXT-LIST (ARR_SZ) X (AG 'USED_LST ASET) ASET)))
  :TOP (:CONTRAPOSE 35)
  (:CLAIM
       (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                          (ASET-ANEXT-LIST (ARR_SZ) X (AG 'USED_LST ASET) ASET)))
    :HINTS (("Goal" :USE (:INSTANCE ACL2::MEMBER-EQUAL-APPEND
                                     (X (+ (ARR_SZ) 1))
                                     (A (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) X ASET))
                                     (B (ASET-ANEXT-LIST (ARR_SZ) X (AG 'USED_LST ASET) ASET))))))
  (:CLAIM (NOT (NULL (ASET-ANEXT-LIST (ARR_SZ) X (AG 'USED_LST ASET) ASET))))
  (:CLAIM (= (ASET-USED-LIST ASET)
             (APPEND (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) (AG 'USED_LST ASET) ASET)
                     (LIST (AG 'USED_LST ASET)))))
  (:CONTRAPOSE 38)
  (:DIVE 1 2 1)
  (:= (APPEND (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) X ASET)
              (ASET-ANEXT-LIST (ARR_SZ) X (AG 'USED_LST ASET) ASET)))
  :TOP (:CONTRAPOSE 38)
  (:CLAIM (= (ASET-USED-LIST ASET)
             (APPEND (APPEND (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) X ASET)
                             (ASET-ANEXT-LIST (ARR_SZ) X (AG 'USED_LST ASET) ASET))
                     (LIST (AG 'USED_LST ASET)))))
  (:CONTRAPOSE 39)
  (:DIVE 1 2 1 2)
  (:REWRITE ASET-ANEXT-LIST-COUNTDOWN--THM)
  (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
  (:DIVE 2 1)
  (:= (ARR_SZ))
  :UP :UP
  (:= (APPEND (LIST X)
              (ASET-ANEXT-LIST (ARR_SZ) (AG X (AG 'ANEXT ASET)) (AG 'USED_LST ASET) ASET)))
  :TOP (:CONTRAPOSE 39)
  (:CLAIM (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                             (ASET-USED-LIST ASET))))
  (:CONTRAPOSE 40)
  (:DIVE 2)
  (:= (APPEND (APPEND (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) X ASET)
                      (LIST X)
                      (ASET-ANEXT-LIST (ARR_SZ) (AG X (AG 'ANEXT ASET)) (AG 'USED_LST ASET) ASET))
              (LIST (AG 'USED_LST ASET))))
  :TOP (:CONTRAPOSE 40)
  (:CLAIM
   (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                      (APPEND (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) X ASET)
                              (LIST X)
                              (ASET-ANEXT-LIST (ARR_SZ) (AG X (AG 'ANEXT ASET)) (AG 'USED_LST ASET) ASET))))
   :HINTS (("Goal" :USE
            (:INSTANCE NOT-MEMBER-APPEND--THM
                        (X (+ (ARR_SZ) 1))
                        (A (APPEND (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) X ASET)
                                    (LIST X)
                                    (ASET-ANEXT-LIST (ARR_SZ) (AG X (AG 'ANEXT ASET)) (AG 'USED_LST ASET) ASET)))
                       (B (LIST (AG 'USED_LST ASET)))))))
  (:CLAIM
   (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                      (APPEND (LIST X)
                              (ASET-ANEXT-LIST (ARR_SZ) (AG X (AG 'ANEXT ASET)) (AG 'USED_LST ASET) ASET))))
   :HINTS (("Goal" :USE
            (:INSTANCE ACL2::MEMBER-EQUAL-APPEND
                        (X (+ (ARR_SZ) 1))
                        (A (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) X ASET))
                        (B (APPEND (LIST X)
                                   (ASET-ANEXT-LIST (ARR_SZ) (AG X (AG 'ANEXT ASET)) (AG 'USED_LST ASET) ASET)))))))
  (:CLAIM
    (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                       (ASET-ANEXT-LIST (ARR_SZ) (AG X (AG 'ANEXT ASET)) (AG 'USED_LST ASET) ASET)))
    :HINTS (("Goal" :USE
             (:INSTANCE ACL2::MEMBER-EQUAL-APPEND
                         (X (+ (ARR_SZ) 1))
                         (A (LIST X))
                         (B (ASET-ANEXT-LIST (ARR_SZ) (AG X (AG 'ANEXT ASET)) (AG 'USED_LST ASET) ASET))))))
  (:CONTRAPOSE 41)
  (:DIVE 2 1)
  (:CLAIM (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                             (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) X ASET))))
  (:REWRITE ASET-ANEXT-LIST-COUNTDOWN--THM)
  (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
  (:DIVE 2 1)
  (:= (ARR_SZ))
  :UP :UP
  (:= (APPEND (LIST (USED_HEAD ASET))
              (ASET-ANEXT-LIST (ARR_SZ)
                               (AG (USED_HEAD ASET)
                                   (AG 'ANEXT ASET))
                               X ASET)))
  :TOP (:CONTRAPOSE 41)
  (:CLAIM (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                             (APPEND (LIST (USED_HEAD ASET))
                                     (ASET-ANEXT-LIST (ARR_SZ)
                                                      (AG (USED_HEAD ASET)
                                                          (AG 'ANEXT ASET))
                                                      X ASET))))
   :HINTS (("Goal" :USE
            (:INSTANCE ACL2::MEMBER-EQUAL-APPEND
                        (X (+ (ARR_SZ) 1))
                        (A (APPEND (LIST (USED_HEAD ASET))
                                   (ASET-ANEXT-LIST (ARR_SZ)
                                                    (AG (USED_HEAD ASET)
                                                        (AG 'ANEXT ASET))
                                                    X ASET)))
                        (B (APPEND (LIST (ASET_FIND_VAL_FROM (USED_HEAD ASET) VAL ASET))
                                   (ASET-ANEXT-LIST (ARR_SZ)
                                                    (AG X (AG 'ANEXT ASET))
                                                    (AG 'USED_LST ASET)
                                                    ASET)))))))
  (:CLAIM (NOT (MEMBER-EQUAL (+ (ARR_SZ) 1)
                             (ASET-ANEXT-LIST (ARR_SZ)
                                              (AG (USED_HEAD ASET)
                                                  (AG 'ANEXT ASET))
                                              X ASET)))
     :HINTS (("Goal" :USE (:INSTANCE ACL2::MEMBER-EQUAL-APPEND
                                      (X (+ (ARR_SZ) 1))
                                      (A (LIST (USED_HEAD ASET)))
                                      (B (ASET-ANEXT-LIST (ARR_SZ)
                                                          (AG (USED_HEAD ASET)
                                                              (AG 'ANEXT ASET))
                                                          X ASET))))))
  (:CLAIM (NO-DUPLICATESP-EQUAL
           (APPEND (APPEND (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) X ASET)
                           (ASET-ANEXT-LIST (ARR_SZ) X (AG 'USED_LST ASET) ASET))
                   (LIST (AG 'USED_LST ASET)))))
  (:CONTRAPOSE 47)
  (:DIVE 1 1 1 2)
  (:REWRITE ASET-ANEXT-LIST-COUNTDOWN--THM)
  (:REWRITE ASET-ANEXT-LIST-OPENER--THM)
  (:DIVE 2 1)
  (:= (ARR_SZ))
  :UP :UP
  (:= (APPEND (LIST X)
              (ASET-ANEXT-LIST (ARR_SZ) (AG X (AG 'ANEXT ASET)) (AG 'USED_LST ASET) ASET)))
  :TOP (:CONTRAPOSE 47)
  (:CLAIM (= (APPEND (ASET-ANEXT-LIST (ARR_SZ) X (AG 'USED_LST ASET) ASET)
                     (LIST (AG 'USED_LST ASET)))
             (APPEND (LIST X)
                     (ASET-ANEXT-LIST (ARR_SZ)
                                      (AG X (AG 'ANEXT ASET))
                                      (AG (AG 'USED_LST ASET)
                                          (AG 'ANEXT ASET))
                                      ASET)))
    :HINTS (("Goal" :USE (:INSTANCE ASET-ANEXT-LIST-SHIFT-ANEXT--THM
                                     (COUNTDOWN (ARR_SZ))
                                     (IDX X)
                                     (TL (AG 'USED_LST ASET))))))
  (:CONTRAPOSE 38)
  (:DIVE 1 2)
  (:= (APPEND (ASET-ANEXT-LIST (ARR_SZ) (USED_HEAD ASET) X ASET)
              (APPEND (ASET-ANEXT-LIST (ARR_SZ) X (AG 'USED_LST ASET) ASET)
                      (LIST (AG 'USED_LST ASET)))))
  (:DIVE 2)
  (:= (APPEND (LIST X)
              (ASET-ANEXT-LIST (ARR_SZ)
                               (AG X (AG 'ANEXT ASET))
                               (AG (AG 'USED_LST ASET)
                                   (AG 'ANEXT ASET))
                               ASET)))
  (:DIVE 2 3)
  (:= (USED_HEAD ASET))
  :TOP (:CONTRAPOSE 38)
  :BASH))


(defthm not-intersectp-a-b-member-a-not-member-b--thm
  (implies
   (and (not (intersectp-equal a b))
        (member-equal x a))
   (not (member-equal x b))))


(defthmd not-intersectp-a-b-member-a-member-b-ne--thm
  (implies
   (and (not (intersectp-equal a b))
        (member-equal x a)
        (member-equal y b))
   (not (= x y))))


(in-theory (disable ANEXT-ARRP-HELPER-ARCDP--THM ASET-ANEXT-LIST ARCDP))
