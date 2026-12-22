#!/bin/bash
# cmpk.sh a.dig b.dig: main's tables, and the tables of activations keyed by call string + input hash (unkeyed @0 left out)
a=$(mktemp); b=$(mktemp); grep -v "^ " $1 | sort > $a; grep -v "^ " $2 | sort > $b
root=$(diff <(grep -v ">" $a) <(grep -v ">" $b) | grep -c "^[<>]")
ka=$(mktemp); kb=$(mktemp); grep ">" $a | grep -v "@0000000000000000>" > $ka; grep ">" $b | grep -v "@0000000000000000>" > $kb
acts1=$(awk '{print $1}' $ka | sed 's/>[^>]*$//' | sort -u | wc -l | tr -d ' '); acts2=$(awk '{print $1}' $kb | sed 's/>[^>]*$//' | sort -u | wc -l | tr -d ' ')
cacts=$(comm -12 <(awk '{print $1}' $ka | sed 's/>[^>]*$//' | sort -u) <(awk '{print $1}' $kb | sed 's/>[^>]*$//' | sort -u) | wc -l | tr -d ' ')
cn=$(join <(awk '{print $1, $2}' $ka) <(awk '{print $1, $2}' $kb) | wc -l | tr -d ' ')
d=$(join <(awk '{print $1, $2}' $ka) <(awk '{print $1, $2}' $kb) | awk '$2!=$3' | wc -l | tr -d ' ')
echo "$(basename $1) vs $(basename $2): root_diff=$root keyed_acts=$acts1/$acts2 common_acts=$cacts common_nodes=$cn differ=$d"
rm $a $b $ka $kb
